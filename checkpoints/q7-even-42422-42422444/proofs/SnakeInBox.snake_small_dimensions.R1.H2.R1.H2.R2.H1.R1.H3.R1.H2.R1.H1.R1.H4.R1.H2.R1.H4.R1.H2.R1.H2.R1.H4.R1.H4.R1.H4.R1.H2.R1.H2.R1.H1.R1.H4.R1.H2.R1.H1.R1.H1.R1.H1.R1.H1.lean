import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s36125 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 945866977925742612) (lf 1106053)) (node (lf 101716168319113) (lf 9150485866255372320796) (lf 9224471030620763357266) (lf 101716168319113)) (node (lf 8043708269824413548682) (lf 9298239993616737894484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835670185) (lf 7748380183268449107976) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95117487743109) (lf 3277175) (lf 135253218738246) (lf 95117487743109)) (node (lf 16174686377) (lf 8043681228427855724584) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 1157515273717448718) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 137448349712396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3557007381) (lf 981891933633462330) (lf 9224119724561060380708) (lf 3557007381)) (node (lf 16845889723) (lf 9371873825534146887724) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 141298250580004) (lf 14564384969) (lf 14564384969)) (node (lf 140204578660539) (lf 1098956382188765198) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270361) (lf 6346382606463792283672) (lf 134148203773994) (lf 270361)) (node (lf 2105505) (lf 9150666024534118629430) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 5239505895649074839560) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 9076743918260092289038) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 91269800181786) (lf 13356032135)) (node (lf 3020251173) (lf 9298239962830412316700) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849485) (lf 9298276037806919712880) (lf 121509793849485) (lf 121509793849485)) (node (lf 200119438377004) (lf 7748524298456525225992) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 25840603766799) (lf 3391869) (lf 137455463252086) (lf 25840603766799)) (node (lf 16443220149) (lf 9150548923247225389096) (lf 16443220149) (lf 16443220149)) (node (lf 117661972979906) (lf 1157560353694859278) (lf 117661972979906) (lf 117661972979906)) (node (lf 13798732086666477846614) (lf 7748371178268217606156) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 1269787) (lf 7379382255796850196496) (lf 8560181053094384680996) (lf 1269787)) (node (lf 12685107357) (lf 8043591159733843034158) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 1107976775717404705) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 693632410759413774) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99517413499013) (lf 7822230218754297856024) (lf 1126015363751493674) (lf 99517413499013)) (node (lf 179226167279687) (lf 8855419042361449857082) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587295) (lf 639585918440816648) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 16778215444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001325701) (lf 3473761) (lf 127554355527716) (lf 92919001325701)) (node (lf 26941189349391) (lf 9150485867354883948574) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 747672313591545864) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 6051171644292049518604) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955783) (lf 918841536031588368) (lf 1098962979258712090) (lf 113810124955783)) (node (lf 16577388711) (lf 9371729710346070769708) (lf 16577388711) (lf 16577388711)) (node (lf 120960776315090) (lf 344097) (lf 120960776315090) (lf 120960776315090)) (node (lf 66528306077753) (lf 1125976880844193804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 837756402579759242) (lf 6346436645261274316816) (lf 909818389160345638) (lf 837756402579759242)) (node (lf 8523341871) (lf 8043618184630142189620) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 141301337702468) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 7453232281387094294542) (lf 2105473) (lf 2105473))) (node (node (lf 100616656707719) (lf 7600815248872875294748) (lf 1044950569250865220) (lf 100616656707719)) (node (lf 57729796874311) (lf 8855392028460266979400) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105561) (lf 1098953083653881864) (lf 2105561) (lf 2105561)) (node (lf 3195179) (lf 1044925280483049492) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624270987) (lf 3309933) (lf 14093533226) (lf 13624270987)) (node (lf 3288719401) (lf 8043564134837543878696) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 1157516373094875148) (lf 5436465225) (lf 5436465225)) (node (lf 68727329415253) (lf 945832893064839180) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79724190736521) (lf 878300894926897196) (lf 8560235090792355086362) (lf 79724190736521)) (node (lf 12416622745) (lf 8043618180232095678508) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176198) (lf 16509747233) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827377979483) (lf 9002956940865608237068) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 990879889489084556) (lf 9371765723749927010320) (lf 7748542329347709157414) (lf 990879889489084556)) (node (lf 1056831) (lf 8043744285419708792884) (lf 1056831) (lf 1056831)) (node (lf 6241755165) (lf 1157540566511796298) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 1044913185855406094) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999397) (lf 7527082315773431414812) (lf 9224471024023693590598) (lf 57728185999397)) (node (lf 1044953874296258696) (lf 8855419052257054507084) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642281) (lf 693629113969360904) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 127550328487956) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1126010965704917012) (lf 1597575)) (node (lf 6789194545579406164104) (lf 8043699236229295472668) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 8855419057754612645974) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 945830694041763848) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 112711552868493) (lf 3424633) (lf 134153975529546) (lf 112711552868493)) (node (lf 1491124) (lf 7822338313941447966760) (lf 1491124) (lf 1491124)) (node (lf 1728595) (lf 78068144414734) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 693631312992616460) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 1080973874818842696) (lf 945846087204552740) (lf 46731190542357)) (node (lf 4094124085) (lf 8855401020266358947884) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1157540563961659428) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663316666) (lf 91268994875406) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319065) (lf 6420178589958019465240) (lf 945864778902454314) (lf 1319065)) (node (lf 1728707) (lf 9372080996614564446262) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 6124949611188743929864) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 9224480000436622770190) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3293523) (lf 111061009776666) (lf 40133852274697)) (node (lf 4094009381) (lf 7527046288075924013086) (lf 4094009381) (lf 4094009381)) (node (lf 990906280989769868) (lf 17247535137) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114734799) (lf 7748542312855034740744) (lf 17114734799) (lf 17114734799))) (node (node (lf 1215997190170869775) (lf 3506557) (lf 7748371185964799000602) (lf 1215997190170869775)) (node (lf 1098981675520925860) (lf 9298239969427482083368) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 141298384551956) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672215) (lf 747674508521160716) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3959660571) (lf 6641530507245635469328) (lf 8560199067492894195748) (lf 3959660571)) (node (lf 16980091061) (lf 8855337970971087274030) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 141300532297770) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 8559982882616152113166) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682631073957) (lf 7822338305145354944536) (lf 1126034055449444394) (lf 1026919682631073957)) (node (lf 118210990497927) (lf 9150666026733141884986) (lf 118210990497927) (lf 118210990497927)) (node (lf 729169) (lf 8559928836122088685576) (lf 729169) (lf 729169)) (node (lf 3260709) (lf 84666958954516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110512261177481) (lf 3162467) (lf 11140415526) (lf 110512261177481)) (node (lf 11142112670088899674126) (lf 9298140884738121613342) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 122609439695047) (lf 1157533965012746248) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175145169) (lf 7453124193896525578252) (lf 16175145169) (lf 16175145169))) (node (node (lf 7600842263877932630150) (lf 954870333587488792) (lf 909811792090791962) (lf 7600842263877932630150)) (node (lf 3825639465) (lf 7822230229749414133804) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254355) (lf 2105412) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955257345633878072) (lf 1044912086343778316) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 981886983952621706) (lf 8043537100045640073232) (lf 1125991174495354918) (lf 981886983952621706)) (node (lf 12819325087) (lf 7600977391653600460852) (lf 12819325087) (lf 12819325087)) (node (lf 8191345281055680184474) (lf 141303619682372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056881) (lf 9224119712466432475150) (lf 1056881) (lf 1056881))) (node (node (lf 95668787273862) (lf 7527046286976412385308) (lf 1108019656671526980) (lf 95668787273862)) (node (lf 48933166948361) (lf 8855419050058031251528) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445732885817342951584) (lf 90169080578056) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326251) (lf 91262283989012) (lf 3326251) (lf 3326251)))) (node (node (node (lf 42333143965709) (lf 3408241) (lf 16778215466) (lf 42333143965709)) (node (lf 3288702993) (lf 7379517376979811090472) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 141296639967244) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 1125976880844013580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059465) (lf 963877534184423468) (lf 9003056027753991962650) (lf 114908697059465)) (node (lf 33539064422427) (lf 9298059827641410191404) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108007568553951430) (lf 141297579278362) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727731871803) (lf 9224416948942327840780) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882915343) (lf 7600959357463881646096) (lf 9224281855247157641254) (lf 52228882915343)) (node (lf 1564849) (lf 9372026952319524274228) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 1157562556744679498) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 7453376396575170412558) (lf 3211529) (lf 3211529))) (node (node (lf 89464347826477860678565896) (lf 9371756723147742019612) (lf 9076743951245441122378) (lf 89464347826477860678565896)) (node (lf 50033081294923) (lf 9298239989218691383372) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098088) (lf 9224065665972369047560) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375425) (lf 108856349327380) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 11074084997) (lf 3539273) (lf 1126015363751493652) (lf 11074084997)) (node (lf 32438747504683) (lf 8043735265026314502172) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167996997) (lf 9298276023513268551766) (lf 5167996997) (lf 5167996997)) (node (lf 16846250187) (lf 1125974681820938248) (lf 16846250187) (lf 16846250187))) (node (node (lf 112711552966797) (lf 3539321) (lf 134154512400466) (lf 112711552966797)) (node (lf 64324987297813) (lf 9371864816135868874792) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718215763) (lf 891801246435426318) (lf 7718215763) (lf 7718215763)) (node (lf 1117027413064843444) (lf 9002704739286475030540) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10330573028833030774792) (lf 1144026468625399884) (lf 891802890871013412) (lf 10330573028833030774792)) (node (lf 4094074925) (lf 9298140892434703007788) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 1157560355171254308) (lf 16711884953) (lf 16711884953)) (node (lf 8389615733) (lf 111060204470286) (lf 8389615733) (lf 8389615733))) (node (node (lf 160531650773029) (lf 6420223625954293252120) (lf 945866977925742634) (lf 160531650773029)) (node (lf 178125984563269) (lf 8043699252721969889338) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070927) (lf 7453115184498247565320) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 344084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188989886728962057) (lf 3359063) (lf 135250265948186) (lf 1188989886728962057)) (node (lf 846773498580074636) (lf 7600896314765679738910) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104534087) (lf 1157503178686709768) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114685615) (lf 9076743914961557405704) (lf 17114685615) (lf 17114685615))) (node (node (lf 113809185431691) (lf 3441023) (lf 747682203357724698) (lf 113809185431691)) (node (lf 1396149973103861798) (lf 9372080988917983051816) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 48933972254741) (lf 141302814277652) (lf 48933972254741) (lf 48933972254741)) (node (lf 139654621749462) (lf 8560036924712169029644) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 6107160603) (lf 7822122127965194256400) (lf 8560235096289913225252) (lf 6107160603)) (node (lf 1564735) (lf 9371900848231422787630) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 141303619682346) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093889002893577273406) (lf 7305649321597894688782) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1368103) (lf 9372026936926361485336) (lf 1044943972181000260) (lf 1368103)) (node (lf 927851487757353094) (lf 9372062984415078187066) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1827025) (lf 738665108095533064) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 1098962979258581012) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7379454313395251101828) (lf 3309923) (lf 115459861659686) (lf 7379454313395251101828)) (node (lf 11879702671) (lf 9372026940224896368670) (lf 11879702671) (lf 11879702671)) (node (lf 122609439694991) (lf 1157559253780561928) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986913395) (lf 9395404812) (lf 7986913395) (lf 7986913395))) (node (node (lf 1187857) (lf 954870333855924252) (lf 1125984577425801242) (lf 1187857)) (node (lf 8120639529) (lf 9371756731943835041836) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822162) (lf 17248632906) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641238713) (lf 9002902897670079692812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237069845) (lf 7600833256674315042832) (lf 1044926379994939430) (lf 51129237069845)) (node (lf 17114325175) (lf 8855355988668131672116) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 945864778902454305) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 945833992576647182) (lf 2105585) (lf 2105585))) (node (node (lf 26940786663461) (lf 8043555121041219354652) (lf 8560199086184591867974) (lf 26940786663461)) (node (lf 128107132035271) (lf 9372026963314640552008) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 108860778528776) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 945847186716147732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1207006484530069517) (lf 3506545) (lf 15570108484) (lf 1207006484530069517)) (node (lf 11879702701) (lf 7527109343968265453608) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 1157559254048997388) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681396) (lf 9395585036) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7674638256168252850316) (lf 963877534318641198) (lf 747687700915863588) (lf 7674638256168252850316)) (node (lf 67624193450011) (lf 8043699245025388494892) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401625) (lf 1157540563290570778) (lf 5973401625) (lf 5973401625)) (node (lf 13946306041455445950554) (lf 738668406630416398) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 105014032031887) (lf 8855355968876922372112) (lf 9003056034351061729318) (lf 105014032031887)) (node (lf 1548465) (lf 9150485880549023481910) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1157560358258262098) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 9076689875064563744782) (lf 3195149) (lf 3195149))) (node (node (lf 128104447402149) (lf 7600896313666168111132) (lf 9224416983027188301898) (lf 128104447402149)) (node (lf 181425459019851) (lf 9372081008709192351820) (lf 181425459019851) (lf 181425459019851)) (node (lf 132506789388489) (lf 7453223270889304653832) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506497) (lf 134148203773972) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 11208302727) (lf 3260747) (lf 1108019656671526932) (lf 11208302727)) (node (lf 163831125229611) (lf 9150566931048665137180) (lf 163831125229611) (lf 163831125229611)) (node (lf 44535388872717) (lf 9372026973210245202010) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389238829) (lf 1098953083654275080) (lf 8389238829) (lf 8389238829))) (node (node (lf 7527046286980976582794) (lf 3277179) (lf 135255500439656) (lf 7527046286980976582794)) (node (lf 93091568025198314593222676) (lf 9371873823335123632168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718264915) (lf 1098966829294845966) (lf 7718264915) (lf 7718264915)) (node (lf 69827109511255) (lf 738667307521572876) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118757994471560) (lf 5829855753602429288464) (lf 1098968476817063972) (lf 118757994471560)) (node (lf 8389107757) (lf 9372026947921477763116) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905995) (lf 141298384584742) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389566525) (lf 135249460641806) (lf 8389566525) (lf 8389566525))) (node (node (lf 125905692598437) (lf 7527046284777389129752) (lf 1126010965704917034) (lf 125905692598437)) (node (lf 47834058006599) (lf 8043735281518988918842) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 639585915219591176) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 14093533204) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 11006410788) (lf 110511187370119)) (node (lf 103365704188044) (lf 9150422816960100646942) (lf 103365704188044) (lf 103365704188044)) (node (lf 12322848423588720623630) (lf 693629111620550664) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139654084772014) (lf 9224470989938833129480) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 113810124972175) (lf 878285499884830736) (lf 9076545766473557393434) (lf 113810124972175)) (node (lf 12416639143) (lf 7600842279266732589100) (lf 12416639143) (lf 12416639143)) (node (lf 102762974726248130400518164) (lf 17248239642) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139654554370230) (lf 909804095509184524) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 120407194837147) (lf 6198817656675055681552) (lf 9224471005331995918372) (lf 120407194837147)) (node (lf 4228309039) (lf 9372080992216517935150) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356811) (lf 108862456250436) (lf 138003676356811) (lf 138003676356811)) (node (lf 17114816703) (lf 9076536752677232869390) (lf 17114816703) (lf 17114816703))) (node (node (lf 161631833489447) (lf 9297870667660967264284) (lf 1044946171204288580) (lf 161631833489447)) (node (lf 44535120453701) (lf 9150503904843137646664) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810641) (lf 891787497707831304) (lf 1810641) (lf 1810641)) (node (lf 3424553) (lf 90164517175316) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597722763) (lf 3309929) (lf 137450094542886) (lf 9597722763)) (node (lf 12819226767) (lf 7527046293573482151976) (lf 12819226767) (lf 12819226767)) (node (lf 13893165199) (lf 17248124940) (lf 13893165199) (lf 13893165199)) (node (lf 7986896979) (lf 76968632680460) (lf 7986896979) (lf 7986896979))) (node (node (lf 82208726765350394861289480) (lf 900827139132686376) (lf 9002902905366661087258) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 7527109346167288709164) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 15570575464) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 8560199054298754662412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736230924) (lf 7527082309176361648144) (lf 7748524314949199642662) (lf 85837127663781805736230924)) (node (lf 9371806279240076607646) (lf 8043708256622689763380) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 1157559257941311558) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 1125977980355821582) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 6715398554930970476572) (lf 9002956972751445442630) (lf 57727112241161)) (node (lf 128107132035209) (lf 8043735291414593568844) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 134149546344456) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 4563746836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 95118293049483) (lf 3309941) (lf 111063962566726) (lf 95118293049483)) (node (lf 11879686313) (lf 9371783751342576058408) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 141296773791758) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 115458116829196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 679957) (lf 981891933230809140) (lf 7748380198661611896868) (lf 679957)) (node (lf 12685107355) (lf 9371864818334892130348) (lf 12685107355) (lf 12685107355)) (node (lf 8120901705) (lf 1157516374705487908) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140443) (lf 891790796242714638) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 999903581619609742) (lf 9371927853336512643088) (lf 9224480013630762303526) (lf 999903581619609742)) (node (lf 1515681) (lf 9371900852629469298742) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 1157562558757945448) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 9002920913168100835342) (lf 3211535) (lf 3211535))) (node (node (lf 128105521160359) (lf 9150422815860589019164) (lf 9003056058540317540434) (lf 128105521160359)) (node (lf 129207314784459) (lf 9372026966613175435342) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108474212521) (lf 9224110701968642834440) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195205) (lf 945864778902454292) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1138821) (lf 3162439) (lf 1044946171204288532) (lf 1138821)) (node (lf 128105521160357) (lf 7600977378459460927516) (lf 9224480037820018114642) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 9372026969911710318676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621449416) (lf 9076545756577952743432) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 112709673787525) (lf 3309943) (lf 137452242026566) (lf 112709673787525)) (node (lf 16174686353) (lf 9298059825442386935848) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 747675606019481614) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461525) (lf 6051225687487578062860) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704491029) (lf 918844288233209928) (lf 90164517224484) (lf 5704491029)) (node (lf 138001528610971) (lf 8043735273822407524396) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 891802890870751265) (lf 16711885015) (lf 16711885015)) (node (lf 138004481663163) (lf 1125977980355641358) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270353) (lf 6862891440528599253016) (lf 135247849619498) (lf 270353)) (node (lf 9445588753034933305504) (lf 9298239977124063477814) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 630578715964833800) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 9224317870850037137422) (lf 3490065) (lf 3490065)))) (node (node (node (lf 891803995215036551) (lf 3539279) (lf 10335109146) (lf 891803995215036551)) (node (lf 4094009387) (lf 9372026939125384740892) (lf 4094009387) (lf 4094009387)) (node (lf 120960239378634) (lf 9372063014101892137072) (lf 120960239378634) (lf 120960239378634)) (node (lf 17114734827) (lf 9002902895471056437256) (lf 17114734827) (lf 17114734827))) (node (node (lf 43432789811215) (lf 3416479) (lf 738675004102967322) (lf 43432789811215)) (node (lf 16443154597) (lf 9150566937645734903848) (lf 16443154597) (lf 16443154597)) (node (lf 119860996235458) (lf 1157562552718147598) (lf 119860996235458) (lf 119860996235458)) (node (lf 13798732086666477846582) (lf 9076536751577721241612) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 2080612379) (lf 7600743184681767469072) (lf 9076689887159191650340) (lf 2080612379)) (node (lf 16980091067) (lf 9371756733043346669614) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 1107976776456257574) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345000124) (lf 693632412504244238) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125906229502117) (lf 9371765728147973521432) (lf 1099005860212703274) (lf 125906229502117)) (node (lf 179226167328839) (lf 9150566947541339553850) (lf 179226167328839) (lf 179226167328839)) (node (lf 778273) (lf 7305550239107557474312) (lf 778273) (lf 778273)) (node (lf 3178789) (lf 738675003700232212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110511187370117) (lf 3490145) (lf 134151425392676) (lf 110511187370117)) (node (lf 34637770743847) (lf 8043708244528061857822) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448519) (lf 1157516372826439688) (lf 14027448519) (lf 14027448519)) (node (lf 7584161873) (lf 639588115719241740) (lf 7584161873) (lf 7584161873))) (node (node (lf 113811198697607) (lf 954870333050617872) (lf 1107970178647670810) (lf 113811198697607)) (node (lf 1107989974287311014) (lf 6862999537914772619308) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098999269854716114) (lf 1318954) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950943320) (lf 891789696731480076) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 981871590655615114) (lf 6420223621556246741008) (lf 945847186716180518) (lf 981871590655615114)) (node (lf 8523341855) (lf 9371783757939645825076) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855771) (lf 127554154201156) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056895) (lf 7748380186566983991310) (lf 1056895) (lf 1056895))) (node (node (lf 100617059360903) (lf 8043537106642709839900) (lf 1098993765584617540) (lf 100617059360903)) (node (lf 57730333745223) (lf 9298113886230101524552) (lf 57730333745223) (lf 57730333745223)) (node (lf 1777825) (lf 1107960283042840584) (lf 1777825) (lf 1777825)) (node (lf 3244331) (lf 1098968476816801812) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13624369291) (lf 3342701) (lf 15570108458) (lf 13624369291)) (node (lf 3288719377) (lf 8855220874082240544808) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 141296639754252) (lf 7583965263) (lf 7583965263)) (node (lf 68727329415221) (lf 1044912086343385100) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 97316511015053) (lf 900827139401121836) (lf 9002956948562189631514) (lf 97316511015053)) (node (lf 16711622837) (lf 7527172396562072010796) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 17248993398) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979451) (lf 9076743917160580661260) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990895282853224602) (lf 7527109330774125920272) (lf 8560199068592405823526) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 9371909858729212428340) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157552661139882058) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 1098956382189158414) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 7600869292068403839004) (lf 9224480031222948347974) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 9150566957436944203852) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 7305604282303086018568) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473723) (lf 134148203560980) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1044950569250865172) (lf 1597579)) (node (lf 8560118009301034123428) (lf 9371864809538799108124) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388921925) (lf 9150666042126304673878) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621220008) (lf 1044909887320309768) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 95118293049477) (lf 3449251) (lf 135253487173706) (lf 95118293049477)) (node (lf 1523892) (lf 8043699242826365239336) (lf 1523892) (lf 1523892)) (node (lf 50033618231379) (lf 78073982959630) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748884) (lf 7305604284502109274124) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 46732801155093) (lf 1144024269602144328) (lf 1044925280483098660) (lf 46732801155093)) (node (lf 4094124077) (lf 9298122878036193493036) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 1044925280483049505) (lf 14564368537) (lf 14564368537)) (node (lf 1135045110511911098) (lf 9529802766) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319057) (lf 6862900447727854010392) (lf 1098987168514752554) (lf 1319057)) (node (lf 46734412161093) (lf 8043681238323460374586) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 630578717441228808) (lf 6375989279) (lf 6375989279)) (node (lf 3473689) (lf 10334978068) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 115459056353306) (lf 40134926016521)) (node (lf 3020201997) (lf 7379481342685233922078) (lf 3020201997) (lf 3020201997)) (node (lf 120960038027404) (lf 141300800765985) (lf 120960038027404) (lf 120960038027404)) (node (lf 17114734767) (lf 8560199052099731406856) (lf 17114734767) (lf 17114734767))) (node (node (lf 1216014783430656015) (lf 3359103) (lf 8560027925209495666714) (lf 1216014783430656015)) (node (lf 1499191) (lf 9372026945722454507560) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 17247322132) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672183) (lf 7305658327697637818380) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6107144219) (lf 6862891436130552741904) (lf 9002920925262728740900) (lf 6107144219)) (node (lf 12684992669) (lf 9150485876150976970798) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 115457378631722) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243728991) (lf 9002704740385986658318) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1026915284316102788) (lf 8855355973274968883224) (lf 1126035154961088554) (lf 1026915284316102788)) (node (lf 118211393151111) (lf 9298239979323086733370) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194915959185433296928) (lf 9002650693891923230728) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 891797393312530452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261243017) (lf 3195235) (lf 11140628518) (lf 110512261243017)) (node (lf 11142112670088899641358) (lf 9371927861033094037534) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893198023) (lf 1157536164036034568) (lf 13893198023) (lf 13893198023)) (node (lf 16175145137) (lf 7748272099076415275020) (lf 16175145137) (lf 16175145137))) (node (node (lf 7600842271574581174410) (lf 878294296783290396) (lf 945840589646626842) (lf 7600842271574581174410)) (node (lf 3825639449) (lf 7896017206044386557996) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 13288874054) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775554793) (lf 1098955282677530636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 6862963493724590800912) (lf 891803990382641190) (lf 1286173)) (node (lf 17114325179) (lf 7822338320538517733428) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 141303753916484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105599) (lf 78069889318926) (lf 2105599) (lf 2105599))) (node (node (lf 100066833784966) (lf 7600833263271384809500) (lf 1126034055449444420) (lf 100066833784966)) (node (lf 57729259970569) (lf 9150566955237920948296) (lf 57729259970569) (lf 57729259970569)) (node (lf 2900082) (lf 91268592222216) (lf 2900082) (lf 2900082)) (node (lf 3359023) (lf 91264028819476) (lf 3359023) (lf 3359023)))) (node (node (node (lf 42334217707533) (lf 3441009) (lf 13288128580) (lf 42334217707533)) (node (lf 3288670225) (lf 8855256902879259574312) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 1157533965281181708) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 84671790792716) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 97316510998665) (lf 981891932693938220) (lf 9224416956638909235226) (lf 97316510998665)) (node (lf 67624059232299) (lf 9371846803936382615596) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973401685) (lf 88521021358106) (lf 5973401685) (lf 5973401685)) (node (lf 69827243696219) (lf 9224470992137856385036) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 52231030431771) (lf 9150485859658302554128) (lf 8560235097389424853030) (lf 52231030431771)) (node (lf 1564833) (lf 9372080995515052818484) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1044950573076250706) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 7748524301755060109326) (lf 3293449) (lf 3293449))) (node (node (lf 97318121824421) (lf 6863008536317934354460) (lf 9224317903835385970762) (lf 97318121824421)) (node (lf 1486237360290627659) (lf 9372026965513663807564) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621357445551554600) (lf 6125057697579801018376) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408193) (lf 111055641018388) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 11074117765) (lf 3162443) (lf 1099005860212703252) (lf 11074117765)) (node (lf 1342104577880981547) (lf 8043744272225569259548) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 42336231399437) (lf 9372081014206750490710) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533773) (lf 909801896486141960) (lf 8389533773) (lf 8389533773))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 135254024044626) (lf 6346382602072256233604)) (node (lf 11363464596172608667668) (lf 7822347321140702724136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 63228026216531) (lf 945844441963970574) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135041811574325428) (lf 9076491715581447454732) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84628054252200188107194376) (lf 1135039060579942512) (lf 909817289648930852) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 9371927868729675431980) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1125990077601628196) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 115458251046926) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 160532187643941) (lf 7600815246673852039192) (lf 1044946171204288554) (lf 160532187643941)) (node (lf 178126521434181) (lf 9298077849736501100602) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587355) (lf 7748263089678137262088) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 557076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454791) (lf 3424599) (lf 137449289236506) (lf 92918464454791)) (node (lf 103365905588388) (lf 7896044219945569435678) (lf 103365905588388) (lf 103365905588388)) (node (lf 43435743043599) (lf 141296371138568) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772278959) (lf 9224317867551502254088) (lf 15772278959) (lf 15772278959))) (node (node (lf 87420906365063) (lf 3473791) (lf 747682205102555162) (lf 87420906365063)) (node (lf 11437512784544570728486) (lf 6641611587432091074604) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327672045637) (lf 141303619682324) (lf 64327672045637) (lf 64327672045637)) (node (lf 139654621749430) (lf 9076545758776975998988) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 50031738740763) (lf 7895909104260166680592) (lf 9002956954059747770404) (lf 50031738740763)) (node (lf 4228341807) (lf 9150666020136072118318) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 141303753916458) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093889002893308837950) (lf 7453223274187839537166) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 30239724216359) (lf 9372080980121890029592) (lf 1098987168514752580) (lf 30239724216359)) (node (lf 963880284776317062) (lf 9372080998813587701818) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2105567) (lf 747672307484491784) (lf 2105567) (lf 2105567)) (node (lf 3227943) (lf 1107970178647539732) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7379454317793297612932) (lf 3342691) (lf 127554489745446) (lf 7379454317793297612932)) (node (lf 105015105872015) (lf 9372080983420424912926) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893197967) (lf 1157560353292206088) (lf 13893197967) (lf 13893197967)) (node (lf 8255348851) (lf 693631310173995020) (lf 8255348851) (lf 8255348851))) (node (node (lf 9346855575561) (lf 878300893987373086) (lf 7453376403172240179226) (lf 9346855575561)) (node (lf 8120639513) (lf 6863008545114027376684) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 14093533217) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 9076689873965052117004) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 33537051025421) (lf 8043555114444149587984) (lf 1098969576328691750) (lf 33537051025421)) (node (lf 12819226783) (lf 9371864822732938641460) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 945864782056669254) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 1044913185855193102) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174565) (lf 8855211860285916020764) (lf 9002920943954426413126) (lf 31338833174565)) (node (lf 114912455614601) (lf 9298276015816687157320) (lf 114912455614601) (lf 114912455614601)) (node (lf 15705342146) (lf 111059801817096) (lf 15705342146) (lf 15705342146)) (node (lf 3424565) (lf 1044926379994693652) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1207006484530167821) (lf 3539313) (lf 16375513156) (lf 1207006484530167821)) (node (lf 11879702697) (lf 7600896320263237877800) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 1157560353560641548) (lf 14027448525) (lf 14027448525)) (node (lf 13724918087124272185396) (lf 9395798028) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7674638256168252850312) (lf 900827139937992756) (lf 747687702660694052) (lf 7674638256168252850312)) (node (lf 67623924883483) (lf 8855355984270085161004) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973385289) (lf 1157552657918656538) (lf 5973385289) (lf 5973385289)) (node (lf 13946297033705831219258) (lf 747675606019375118) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 122606218076303) (lf 9298077826646756917264) (lf 9076843010646034153510) (lf 122606218076303)) (node (lf 1548449) (lf 9298059833138968330294) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 1157562557281550418) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 9224263827654508593166) (lf 3244301) (lf 3244301))) (node (node (lf 97318121824393) (lf 7896044218846057807900) (lf 9076897073632771997770) (lf 97318121824393)) (node (lf 120410416455883) (lf 8043735292514105196622) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789388457) (lf 7748371176069194350600) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522881) (lf 135247849619476) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13355786375) (lf 3293515) (lf 1126034055449444372) (lf 13355786375)) (node (lf 1417261) (lf 9298140883638609985564) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 9298276025712291807322) (lf 51132458639373) (lf 51132458639373)) (node (lf 200119438671948) (lf 1107960283043233800) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 7527046286980775231620) (lf 3309947) (lf 137454523727976) (lf 7527046286980775231620)) (node (lf 12416622757) (lf 8043735271623384268840) (lf 12416622757) (lf 12416622757)) (node (lf 12470512453668972429395) (lf 1157559254183215118) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 69827109511223) (lf 738667309266403340) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118759605141657) (lf 6346364587667236257808) (lf 1107975676206022692) (lf 118759605141657)) (node (lf 8389107741) (lf 9298276000423524368428) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 141298384797734) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 137448483930126) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517145063557) (lf 7822194189957278826520) (lf 1044950569250865194) (lf 99517145063557)) (node (lf 1468220762757857351) (lf 8855392020763685584954) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 78074452492296) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 15570108436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110512261111943) (lf 3375457) (lf 108862657576996) (lf 110512261111943)) (node (lf 846773498580074636) (lf 9297996769550045495326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322848423588720590862) (lf 738665108095639560) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 131957100495022) (lf 9224479997138087886856) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 113811198713999) (lf 878288798419763216) (lf 891797393312661530) (lf 113811198713999)) (node (lf 16577405111) (lf 7822203208151649861676) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771155) (lf 11007172644) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 945832893065019404) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558603) (lf 6862900443329807499280) (lf 9224480012531250675748) (lf 102814874558603)) (node (lf 4228309023) (lf 9371765743541136310324) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 108860308766788) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783967) (lf 9224110705267177717774) (lf 17114783967) (lf 17114783967))) (node (node (lf 161631833538599) (lf 9371657643955939688476) (lf 1098989367538040900) (lf 161631833538599)) (node (lf 48933166964805) (lf 9298077857433082495048) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105565) (lf 909801896485748744) (lf 2105565) (lf 2105565)) (node (lf 3506473) (lf 891802890870751252) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10403029131) (lf 3342697) (lf 557098) (lf 10403029131)) (node (lf 855780697969049742) (lf 7600833269868454576168) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972559) (lf 725164211797442572) (lf 14966972559) (lf 14966972559)) (node (lf 8255332435) (lf 76970377510924) (lf 8255332435) (lf 8255332435))) (node (node (lf 82209907429036952849072140) (lf 918841537642201128) (lf 9076689881661633511450) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 7600896322462261133356) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 17248878696) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854496202495295672) (lf 9002920912068589207564) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 103914386186381) (lf 7600869285471334072336) (lf 8560181054193896308774) (lf 103914386186381)) (node (lf 516157) (lf 9371873829932193398836) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1157560357452955718) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 891790796243107854) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 6862972507520915324956) (lf 9224317901636362715206) (lf 26940786647049)) (node (lf 1044953874766045382) (lf 9298113888429124780108) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 134155989721252) (lf 135249057988616) (lf 134155989721252) (lf 134155989721252)) (node (lf 3522871) (lf 108856349114388) (lf 3522871) (lf 3522871)))) (node (node (node (lf 112710479093899) (lf 3342709) (lf 115462009143366) (lf 112710479093899)) (node (lf 11879686289) (lf 7527172394363048755240) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 10805690382) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 127552744914956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 679963) (lf 1144021519816441908) (lf 8560036937906308562980) (lf 679963)) (node (lf 16845873339) (lf 7822347323339725979692) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 90162772344865) (lf 5973286937) (lf 5973286937)) (node (lf 139105067163867) (lf 909805195020632078) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1318945) (lf 9298239956233342550032) (lf 108856349327402) (lf 1318945)) (node (lf 2105529) (lf 8855401025763917086774) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 1157560360539963508) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 9224281842053018107918) (lf 3244303) (lf 3244303))) (node (node (lf 128104447402121) (lf 9297996768450533867548) (lf 9076843034835289964626) (lf 128104447402121)) (node (lf 129206375243915) (lf 9372081009808703979598) (lf 129206375243915) (lf 129206375243915)) (node (lf 136905372803273) (lf 747672307753074696) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227973) (lf 1044943972181000212) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1597573) (lf 3211591) (lf 1098989367538040852) (lf 1597573)) (node (lf 128104447385737) (lf 7822338307344378200092) (lf 9224480056511715786868) (lf 128104447385737)) (node (lf 8634058123378647646346) (lf 9298276022413756923988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621449384) (lf 891787497708011528) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 95118293082253) (lf 3375481) (lf 115462277578826) (lf 95118293082253)) (node (lf 12550856885) (lf 9371846801737359360040) (lf 12550856885) (lf 12550856885)) (node (lf 16174948497) (lf 747675612126429198) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461493) (lf 6125012663782550487052) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 954873085252239432) (lf 891802890870800420) (lf 5704687637)) (node (lf 16845856923) (lf 9371900847131911159852) (lf 16845856923) (lf 16845856923)) (node (lf 14564384921) (lf 1157533966891794468) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663447770) (lf 84671925010446) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1319071) (lf 7379400274593406222360) (lf 137447141310506) (lf 1319071)) (node (lf 1630403) (lf 9372026953419035902006) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 76974940848136) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 9076897040647423164430) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3162451) (lf 10335322138) (lf 1122313)) (node (lf 3020251149) (lf 9372080982320913285148) (lf 3020251149) (lf 3020251149)) (node (lf 990906280989769868) (lf 9372081028500401651824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175161551) (lf 9076689871766028861448) (lf 16175161551) (lf 16175161551))) (node (node (lf 43433863553039) (lf 3441021) (lf 738675005847797786) (lf 43433863553039)) (node (lf 134702591025317) (lf 9298140890235679752232) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130453186) (lf 1318932) (lf 119861130453186) (lf 119861130453186)) (node (lf 13798705064518622036022) (lf 9224110704167666089996) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 32437673631771) (lf 6198808649475800924176) (lf 9224263839749136498724) (lf 32437673631771)) (node (lf 12685058221) (lf 8043618181331607306286) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 1157560355305472038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 7305604285601620901902) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 125906229436549) (lf 8043618169236979400728) (lf 1126027458379579434) (lf 125906229436549)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 7453124191697502322696) (lf 761937) (lf 761937)) (node (lf 3195173) (lf 747682203089190932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261111941) (lf 3514795) (lf 135250937036836) (lf 110512261111941)) (node (lf 25841409253391) (lf 8855419026968287068190) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858267791) (lf 141296371318792) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584161841) (lf 639588117464072204) (lf 7584161841) (lf 7584161841))) (node (node (lf 6420178585566483398790) (lf 878294296514854936) (lf 1125984577425588250) (lf 6420178585566483398790)) (node (lf 3825655833) (lf 7527082324569524437036) (lf 3825655833) (lf 3825655833)) (node (lf 134155184308437) (lf 2105386) (lf 134155184308437) (lf 134155184308437)) (node (lf 113643749955258445950812216) (lf 909804095509397516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952629915) (lf 7527028265980833103888) (lf 1044926379994726438) (lf 981886983952629915)) (node (lf 12819325111) (lf 7527172400960118521908) (lf 12819325111) (lf 12819325111)) (node (lf 138003407790235) (lf 141302814277700) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056893) (lf 8560036925811680657422) (lf 1056893) (lf 1056893))) (node (node (lf 819750800968704134) (lf 6641602571436743295004) (lf 1108000964973576260) (lf 819750800968704134)) (node (lf 57729259986953) (lf 8855401035659521736776) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 1125974681820758024) (lf 2105553) (lf 2105553)) (node (lf 3260715) (lf 1107975676205760532) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1155085) (lf 3285391) (lf 16375513130) (lf 1155085)) (node (lf 7583703087) (lf 9150368779262130241576) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 88520081833996) (lf 5436465169) (lf 5436465169)) (node (lf 64329148440629) (lf 1098955282677137420) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 114908697059469) (lf 918841537910636588) (lf 9076743924857162055706) (lf 114908697059469)) (node (lf 16711622825) (lf 8855337969871575646252) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068102) (lf 16778535034) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732068443) (lf 9224317869750525509644) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 990895282853224588) (lf 7600896307069098344464) (lf 9002920926362240368678) (lf 990895282853224588)) (node (lf 1564861) (lf 9298140896832749518900) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 1157559258209747018) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 1107963581578117134) (lf 3547567) (lf 3547567))) (node (node (lf 89464347790445215167578120) (lf 7822230220953321111580) (lf 8560235117180634153034) (lf 89464347790445215167578120)) (node (lf 1044953874766045320) (lf 9298140910026889052236) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66527500509225) (lf 7748326140072920563720) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 135247849406484) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 106661890015364) (lf 3375433) (lf 1098993765584617492) (lf 106661890015364)) (node (lf 8560118009301034123400) (lf 8043708243428550230044) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436448843) (lf 9298239994716249522262) (lf 5436448843) (lf 5436448843)) (node (lf 2056427) (lf 1098953083654062088) (lf 2056427) (lf 2056427))) (node (node (lf 112710479093893) (lf 3473785) (lf 137452510462026) (lf 112710479093893)) (node (lf 1523894) (lf 8855355982071061905448) (lf 1523894) (lf 1523894)) (node (lf 63227757764691) (lf 88520216051726) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982748852) (lf 7748326142271943819276) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 46732801187861) (lf 954875284275494988) (lf 1098968476816850980) (lf 46732801187861)) (node (lf 4094124061) (lf 9371909854331165917228) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 1157552658589745188) (lf 16711885001) (lf 16711885001)) (node (lf 1144052309766652090) (lf 9530015758) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1351717) (lf 7600770210677578252312) (lf 1107994367903711274) (lf 1351717)) (node (lf 1459212463857270853) (lf 7600977394952135344186) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523603999) (lf 630578719186059272) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 11006148628) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 127553684439066) (lf 40134926082057)) (node (lf 97318390243469) (lf 8043564129339985739806) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960239378572) (lf 141304022384673) (lf 120960239378572) (lf 120960239378572)) (node (lf 16174932143) (lf 8560235080896750436360) (lf 16174932143) (lf 16174932143))) (node (node (lf 1216014783430770703) (lf 3383707) (lf 9002749782979330211866) (lf 1216014783430770703)) (node (lf 65424767508519) (lf 9298275998224501112872) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 17247535124) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775308983) (lf 7453232280287582666764) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738724379) (lf 7526974222785304559632) (lf 9076707901557701165092) (lf 50031738724379)) (node (lf 16980091053) (lf 7822338317239982850094) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 141301337702442) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093889002893577470046) (lf 9224065669270903930894) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1026919682362613892) (lf 9298077831044803428376) (lf 909835981346619460) (lf 1026919682362613892)) (node (lf 963883583378350274) (lf 9372026955618059157562) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827037) (lf 9126969352) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 945840589646282772) (lf 3326245) (lf 3326245)))) (node (node (node (lf 6198790635083801870468) (lf 3228003) (lf 108862791794726) (lf 6198790635083801870468)) (node (lf 97318524477583) (lf 9150666011339979096094) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 1157540562082611208) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174948529) (lf 8559928838321111941132) (lf 16174948529) (lf 16174948529))) (node (node (lf 7600842271574581174406) (lf 878296495806578716) (lf 1044919782925172762) (lf 7600842271574581174406)) (node (lf 8120639541) (lf 8043591158634331406380) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907539) (lf 17248600134) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775554777) (lf 7453376395475658784780) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944730714125) (lf 7379472327789397770256) (lf 909818389160558630) (lf 15944730714125)) (node (lf 12819292335) (lf 7896125296833490157620) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029609626) (lf 141304022384708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105597) (lf 891790796242894862) (lf 2105597) (lf 2105597))) (node (node (lf 100067236438150) (lf 7822194192156302082076) (lf 1126035154961088580) (lf 100067236438150)) (node (lf 99135754527527676485877768) (lf 9150666034429723279432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925349) (lf 9127149576) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 891803990382395412) (lf 3457327) (lf 3457327)))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 13556596804) (lf 42334217805837)) (node (lf 7583703081) (lf 9150404808059149271080) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 1044923633632083980) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 90169349013516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697043081) (lf 1144021519279570988) (lf 9076897047244492931098) (lf 114908697043081)) (node (lf 67624059232283) (lf 7600977387255553949740) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401673) (lf 141297579491354) (lf 5973401673) (lf 5973401673)) (node (lf 69827243696187) (lf 9529622542) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 10551960982613844549658) (lf 9371846788543219826704) (lf 9002956955159259398182) (lf 10551960982613844549658)) (node (lf 2105535) (lf 8043618185729653817398) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1157552661676752978) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 8560181040999756775438) (lf 3326217) (lf 3326217))) (node (node (lf 101716168335525) (lf 9371765730346996776988) (lf 9003056054142271029322) (lf 101716168335525)) (node (lf 181424653697099) (lf 9298276018015710412876) (lf 181424653697099) (lf 181424653697099)) (node (lf 1621361843598065704) (lf 738665110243147784) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440961) (lf 115454224400404) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 90169349832837) (lf 3195211) (lf 1108013059601661972) (lf 90169349832837)) (node (lf 163830319906859) (lf 8855401011470265925660) (lf 163830319906859) (lf 163830319906859)) (node (lf 6241755211) (lf 9150666044325327929434) (lf 6241755211) (lf 6241755211)) (node (lf 8389533741) (lf 945830694041976840) (lf 8389533741) (lf 8389533741))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 137453047332946) (lf 7526974222789667537028)) (node (lf 11363716799950966136868) (lf 7896134297435675148328) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6107619411) (lf 945833995731091470) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 9224065668171392303116) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 1144046259834699888) (lf 945846087204765732) (lf 119309428007049)) (node (lf 8389107765) (lf 9150666019036560490540) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 1157562554194542628) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615709) (lf 127552879132686) (lf 8389615709) (lf 8389615709))) (node (node (lf 160532187676709) (lf 6641602569237720039448) (lf 1098989367538040874) (lf 160532187676709)) (node (lf 178126521466949) (lf 7822347331036307374138) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070879) (lf 8559919828922833928200) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 13288128532) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110510650499207) (lf 3539287) (lf 91270471270436) (lf 110510650499207)) (node (lf 96768634421388) (lf 8043618172535514284062) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232104534031) (lf 10805641224) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114456239) (lf 9003056017858387312648) (lf 17114456239) (lf 17114456239))) (node (node (lf 96216999387271) (lf 3506559) (lf 7305658335394219212826) (lf 96216999387271)) (node (lf 1396180759832100919) (lf 6862972516317008347180) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 64327135043605) (lf 141303753916436) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050661371592886) (lf 76970377691148) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 6107389979) (lf 8043483056850111528976) (lf 9224317882944665042980) (lf 6107389979)) (node (lf 4228341791) (lf 9298239972726016966702) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 141304022384682) (lf 138003676356819) (lf 138003676356819)) (node (lf 17114816759) (lf 7748371179367729233934) (lf 17114816759) (lf 17114816759))) (node (node (lf 1324087980348211239) (lf 6862900449926877265948) (lf 1126008766681628740) (lf 1324087980348211239)) (node (lf 963883583311200390) (lf 7896125307828606435400) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1826977) (lf 74769609424904) (lf 1826977) (lf 1826977)) (node (lf 3309863) (lf 1125984577425457172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7379454317793767399558) (lf 3178857) (lf 134151559610406) (lf 7379454317793767399558)) (node (lf 12819226791) (lf 6420241649148895789096) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 141296639574028) (lf 14966972615) (lf 14966972615)) (node (lf 7852679251) (lf 738667307118788620) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175837705) (lf 878296496611885096) (lf 7748524308352129875994) (lf 26939175837705)) (node (lf 94300641405253634983526424) (lf 7600878308063751618604) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415315) (lf 14094180434) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360888) (lf 9224263826554996965388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280084) (lf 9371720687753653223440) (lf 1107976775717650470) (lf 85837127663781805736280084)) (node (lf 17114325167) (lf 7822347327737772490804) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 1157540566243360838) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 1098956382188945422) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 9297933718055750565916) (lf 9224281872839343685702) (lf 22542605918217)) (node (lf 128107668906183) (lf 9372062992111659581512) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 115457848393736) (lf 16443580645) (lf 16443580645)) (node (lf 3506485) (lf 1098969576328445972) (lf 3506485) (lf 3506485)))) (node (node (node (lf 95117487743115) (lf 3178869) (lf 16509747268) (lf 95117487743115)) (node (lf 11879702673) (lf 8043618178033072422952) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 1157562552583929868) (lf 14027448521) (lf 14027448521)) (node (lf 13724936101522781667380) (lf 108861046964236) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7674638256168252833928) (lf 918841538447507508) (lf 7305658340891777351716) (lf 7674638256168252833928)) (node (lf 11585104751533025091610) (lf 9150503889449974857772) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901717) (lf 1157560354500165658) (lf 8120901717) (lf 8120901717)) (node (lf 13946306040905085960250) (lf 78068144308238) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 999903581619609754) (lf 9371864802941729341456) (lf 9076897053841562697766) (lf 999903581619609754)) (node (lf 2105533) (lf 9371846809433940754486) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 1157559260223012968) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 7748542316153569624078) (lf 3293453) (lf 3293453))) (node (node (lf 128104984289447) (lf 8043618171436002656284) (lf 9224471026222716846154) (lf 128104984289447)) (node (lf 129206509478091) (lf 9371900865823608832078) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835899593) (lf 8560027915313891016712) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 137447141310484) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 11208351879) (lf 3342667) (lf 1126035154961088532) (lf 11208351879)) (node (lf 3288703019) (lf 9371927859933582409756) (lf 3288703019) (lf 3288703019)) (node (lf 5167947789) (lf 9372063002007264231514) (lf 5167947789) (lf 5167947789)) (node (lf 200119438671916) (lf 1125974681821151240) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 7527046286980976582788) (lf 3342715) (lf 135256305746036) (lf 7527046286980976582788)) (node (lf 16443187381) (lf 9298113868637915480104) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 1107963581577830414) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 7305649320498383061004) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972878685320454280) (lf 6420151563962208682000) (lf 1125990074983940132) (lf 972878685320454280)) (node (lf 12685107381) (lf 9372080991117006307372) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 1157552658723962918) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 6051225688587089690638) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 125906229469349) (lf 7379481339386699038744) (lf 1098993765584617514) (lf 125906229469349)) (node (lf 1468220762757857351) (lf 8043744288718243676218) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587343) (lf 5682236760618164142088) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 16375513108) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 111061680865316) (lf 92918464454789)) (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 1157515273314795528) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654084542638) (lf 639588114242846732) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113811198697611) (lf 878294295977984016) (lf 945840589646413850) (lf 113811198697611)) (node (lf 12819292327) (lf 8855220876281263800364) (lf 12819292327) (lf 12819292327)) (node (lf 134705007206611) (lf 17248321572) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 1044912086343565324) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073885339) (lf 7379409277394614468624) (lf 91264028852262) (lf 120409073885339)) (node (lf 8523341879) (lf 7527109350565335220276) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356763) (lf 141300532297796) (lf 138003676356763) (lf 138003676356763)) (node (lf 17114783935) (lf 747675606287958030) (lf 17114783935) (lf 17114783935))) (node (node (lf 100617059377319) (lf 6346436651858344083484) (lf 1107996566926999620) (lf 100617059377319)) (node (lf 57729259987013) (lf 9371864833728054919240) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 945830694041583624) (lf 1810593) (lf 1810593)) (node (lf 3522857) (lf 909817289648668692) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13624254603) (lf 3178861) (lf 13288128554) (lf 13624254603)) (node (lf 1450033) (lf 8043555127638289121320) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 738667307118895116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 891789696731086860) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072136) (lf 954870334661230632) (lf 9224263834251578359834) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 7822257251347178405932) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 16375881844) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 9224281840953506480140) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 8043591143241168617488) (lf 9002902911963730853926) (lf 121506572230797)) (node (lf 516153) (lf 8043735278220454035508) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 1157562556476244038) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 909805195021025294) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128485) (lf 7527055294175667142684) (lf 9224416980828165046342) (lf 57727649128485)) (node (lf 972891882211819656) (lf 9371900864724097204300) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1908841) (lf 137448081276936) (lf 1908841) (lf 1908841)) (node (lf 3309881) (lf 111055640805396) (lf 3309881) (lf 3309881)))) (node (node (node (lf 112711552835723) (lf 3211639) (lf 127556637229126) (lf 112711552835723)) (node (lf 16174686381) (lf 7600959370658021179432) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 17248141326) (lf 16174948557) (lf 16174948557)) (node (lf 136905641205973) (lf 134149814779916) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1946361877) (lf 1144021519950659638) (lf 9002758795676143108132) (lf 1946361877)) (node (lf 138001394393243) (lf 7896134299634698403884) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 141298250367012) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 945833992576466958) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270367) (lf 9372026932528314974224) (lf 111055641018410) (lf 270367)) (node (lf 1450145) (lf 9371909859828724056118) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 1157562559563251828) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 8560235084195285319694) (lf 3408145) (lf 3408145))) (node (node (lf 97318121808009) (lf 9371783744745506291740) (lf 9224416987425234813010) (lf 97318121808009)) (node (lf 120410416439435) (lf 9298140914424935563348) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803241) (lf 747672309497905160) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 1098987168514752532) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 1138823) (lf 3227975) (lf 1107996566926999572) (lf 1138823)) (node (lf 128104984289417) (lf 7896125283639350624284) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634058124478159274122) (lf 9372081013107238862932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992018976014504) (lf 909801896485928968) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112710479126669) (lf 3408249) (lf 127556905664586) (lf 112710479126669)) (node (lf 12483739828) (lf 7600977385056530694184) (lf 12483739828) (lf 12483739828)) (node (lf 8855378520966094717072) (lf 1157516373229092878) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664330421) (lf 693631311247785996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139004497941) (lf 963880284506996808) (lf 909817289648717860) (lf 29139004497941)) (node (lf 1126004373065261210) (lf 8043744281021662281772) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 1157536165915082788) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663447738) (lf 90169483231246) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1319069) (lf 8043483061248158040088) (lf 909835981346619434) (lf 1319069)) (node (lf 1663171) (lf 9372062982216054931510) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 5682227753418909384712) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 9224470993237368012814) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 108861986488346) (lf 22541666230281)) (node (lf 3288703013) (lf 6346436652957855711262) (lf 3288703013) (lf 3288703013)) (node (lf 114362968260748) (lf 9372081032898448162936) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175161519) (lf 9224263824355973709832) (lf 16175161519) (lf 16175161519))) (node (node (lf 43433863667727) (lf 3473789) (lf 7305649328194964455450) (lf 43433863667727)) (node (lf 134702859460773) (lf 9371927866530652176424) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 2105364) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386258998) (lf 747674506776330252) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 50029859676187) (lf 6346382602065745772560) (lf 7748542328248197529636) (lf 50029859676187)) (node (lf 12685058205) (lf 7600959373956556062766) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357895706) (lf 17247535146) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204125884) (lf 7748326143371455447054) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 810742502202318980) (lf 7822320290746845429784) (lf 1108019656671526954) (lf 810742502202318980)) (node (lf 113812943986823) (lf 9371927876426256826426) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056861) (lf 7748272096877392019464) (lf 1056861) (lf 1056861)) (node (lf 3227941) (lf 84665214124052) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 137449960325156) (lf 110511187435657)) (node (lf 34637770711055) (lf 9150566932148176764958) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448463) (lf 141296371531784) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161131920359472) (lf 7305550241306580729868) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7600770206283894702214) (lf 900827138058944536) (lf 891797393312874522) (lf 7600770206283894702214)) (node (lf 8120639543) (lf 7600869300864496861228) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1318980) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 945832893065232396) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981886983818403978) (lf 7600815242275805528080) (lf 1107976775717437478) (lf 981886983818403978)) (node (lf 12819325103) (lf 9150485879449511854132) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 134151224066116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 9002758783581515202574) (lf 1056889) (lf 1056889))) (node (node (lf 100067236446375) (lf 6862963500321660567580) (lf 1126015363751493700) (lf 100067236446375)) (node (lf 44535120437257) (lf 9150548940839411433544) (lf 44535120437257) (lf 44535120437257)) (node (lf 1712289) (lf 84671522357256) (lf 1712289) (lf 1712289)) (node (lf 3309867) (lf 1125990074983677972) (lf 3309867) (lf 3309867)))) (node (node (node (lf 24740957921293) (lf 3375473) (lf 16509747242) (lf 24740957921293)) (node (lf 3288703017) (lf 9371729708147047514152) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 76974471544844) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 1107962482066096140) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316511015049) (lf 954870334929666092) (lf 9224317877447106904090) (lf 97316511015049)) (node (lf 1531963) (lf 9150485875051465343020) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101254) (lf 17249026170) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732068411) (lf 9003056020057410568204) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 34636696870927) (lf 8043618164838932889616) (lf 9076707902657212792870) (lf 34636696870927)) (node (lf 1564857) (lf 9371927873127721943092) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 1157560357721391178) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 1125977980356034574) (lf 3383707) (lf 3383707))) (node (node (lf 89464347826477860678582280) (lf 8043591149838238384156) (lf 9002956974950468698186) (lf 89464347826477860678582280)) (node (lf 1663051) (lf 9150666036628746534988) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098120) (lf 8559982879317617229832) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3350935) (lf 137447141097492) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9463472261) (lf 3490121) (lf 1108000964973576212) (lf 9463472261)) (node (lf 8560118009301034107016) (lf 9371873816738053865500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 51132458688581) (lf 9372026971011221946454) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925323) (lf 1107960283043020808) (lf 1925323) (lf 1925323))) (node (node (lf 112711552835717) (lf 3506553) (lf 127557442535506) (lf 112711552835717)) (node (lf 1482805) (lf 9298077839840896450600) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 141296774184974) (lf 6107603027) (lf 6107603027)) (node (lf 1135043461982617780) (lf 8559982881516640485388) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10330573028833030774804) (lf 981896882039767116) (lf 1125990074983727140) (lf 10330573028833030774804)) (node (lf 8389107771) (lf 8855419034664868462636) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 1157559255659610148) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 108861181181966) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 8043492068447412797464) (lf 1126008766681628714) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 7822338323837052616762) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 7305541231908302716936) (lf 14967070935) (lf 14967070935)) (node (lf 3522841) (lf 11140382740) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188989886728896521) (lf 3539285) (lf 134150754304026) (lf 1188989886728896521)) (node (lf 103915460010125) (lf 9371765731446508404766) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 137449759055994) (lf 1695823) (lf 1695823)) (node (lf 17114685647) (lf 9002956938666584981512) (lf 17114685647) (lf 17114685647))) (node (node (lf 96216999387275) (lf 3408255) (lf 9076536759274302636058) (lf 96216999387275)) (node (lf 65425170161703) (lf 9372062974519473537064) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327403610181) (lf 141301337702420) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310192311) (lf 7748380185467472363532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3959676955) (lf 7600761199080276983824) (lf 9224281854147646013476) (lf 3959676955)) (node (lf 16980091037) (lf 9298077843139431333934) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 141302814277674) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634616894) (lf 738668407033200654) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1026919682631049348) (lf 9371864807339775852568) (lf 945864778902454340) (lf 1026919682631049348)) (node (lf 7896134315035445444742) (lf 9298276008120105762874) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827033) (lf 693629111150739464) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 1044919782924828692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7379382255801213173892) (lf 3260771) (lf 111061815083046) (lf 7379382255801213173892)) (node (lf 11879702695) (lf 9298239963929923944478) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1157552656710696968) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011328954544) (lf 9224011624975863758860) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7600842271574514024582) (lf 878300893853155356) (lf 1098962979258925082) (lf 7600842271574514024582)) (node (lf 3825541145) (lf 9297969755648862617644) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 13557309514) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456473) (lf 7748524300655548481548) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537051025429) (lf 7527046280379342618640) (lf 945847186716393510) (lf 33537051025429)) (node (lf 12819292319) (lf 8043699249423435006004) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1157536168196784198) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 909805195020812302) (lf 2105593) (lf 2105593))) (node (node (lf 1384489) (lf 7895981168451274506268) (lf 7748542346939895201862) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 9298239987019668127816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 9127362568) (lf 1876163) (lf 1876163)) (node (lf 3522863) (lf 909818389160312852) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1206988891270283277) (lf 3482023) (lf 14093533252) (lf 1206988891270283277)) (node (lf 7583703057) (lf 9371765736944066543656) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1157552656979132428) (lf 5436416017) (lf 5436416017)) (node (lf 13724936103172250681428) (lf 91268860657676) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 114910844559501) (lf 900827139535339566) (lf 9224470999834437779482) (lf 114910844559501)) (node (lf 67624193450027) (lf 7896125292435443646508) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901719) (lf 1157536165243994138) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 693632409685622798) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550798350) (lf 8043699229632225706000) (lf 9076743931454231822374) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 8855337975369133785142) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1157559258746617938) (lf 16980353237) (lf 16980353237)) (node (lf 3178765) (lf 9002902898769591320590) (lf 3178765) (lf 3178765))) (node (node (lf 92919941079177) (lf 7527109337371195686940) (lf 9076843030437243453514) (lf 92919941079177)) (node (lf 181425459003467) (lf 9372062994310682837068) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905372803301) (lf 7305649318299359805448) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473729) (lf 127550328700948) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 9597689991) (lf 3244363) (lf 1126027458379579412) (lf 9597689991)) (node (lf 163831125213227) (lf 8855419025868775440412) (lf 163831125213227) (lf 163831125213227)) (node (lf 5167996941) (lf 9298239996915272777818) (lf 5167996941) (lf 5167996941)) (node (lf 7583932461) (lf 1044909887320522760) (lf 7583932461) (lf 7583932461))) (node (node (lf 7527046280383705464964) (lf 3244411) (lf 134155988795496) (lf 7527046280383705464964)) (node (lf 11363716799950966136852) (lf 8043708250025619996712) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7718232147) (lf 1157552657113350158) (lf 7718232147) (lf 7718232147)) (node (lf 69827109511283) (lf 6125057699778824273932) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 101165808427144) (lf 1144052856904466556) (lf 1044925280483311652) (lf 101165808427144)) (node (lf 4094009373) (lf 9298239971626505338924) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978075) (lf 91270269976614) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615677) (lf 134149948997646) (lf 8389615677) (lf 8389615677))) (node (node (lf 99517413531813) (lf 7379472332187444281368) (lf 1107996566926999594) (lf 99517413531813)) (node (lf 1630279) (lf 8043708259921224646714) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 9002641686692668473352) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 13556596756) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92919001325703) (lf 3391835) (lf 11006197796) (lf 92919001325703)) (node (lf 103365905588364) (lf 8855274911780210950174) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104501263) (lf 17248092168) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654084772046) (lf 9076897037348888281096) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 113809185431687) (lf 3539327) (lf 8560036932408750424090) (lf 113809185431687)) (node (lf 1396180759832092710) (lf 7527055302971760164908) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 102762974726248130400632852) (lf 10805788698) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136356019486902) (lf 891789696731267084) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 102815008792731) (lf 9371648630159615164432) (lf 9076897052742051069988) (lf 102815008792731)) (node (lf 8523341883) (lf 9372026949020989390894) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 108856349327393) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114816735) (lf 9002749776382260445198) (lf 17114816735) (lf 17114816735))) (node (node (lf 161631296618535) (lf 8043492070646436053020) (lf 945866977925742660) (lf 161631296618535)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 74771354255368) (lf 1810649) (lf 1810649)) (node (lf 3326247) (lf 747687700647411732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7379454317793767399556) (lf 3211625) (lf 135251071254566) (lf 7379454317793767399556)) (node (lf 11745419407) (lf 6862963506918730334248) (lf 11745419407) (lf 11745419407)) (node (lf 122609439662223) (lf 10805673996) (lf 122609439662223) (lf 122609439662223)) (node (lf 8255365235) (lf 747674506507747340) (lf 8255365235) (lf 8255365235))) (node (node (lf 44533509398537) (lf 878300894658461736) (lf 8560181047596826542106) (lf 44533509398537)) (node (lf 12416639157) (lf 9371765739143089799212) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 17248698450) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 7748542315054057996300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280076) (lf 7379481334988652527632) (lf 1125991174495567910) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 7896134304032744914996) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 1157552660871446598) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 1107963581577904142) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241189) (lf 9371720694350722990108) (lf 8560235114981610897478) (lf 57727112241189)) (node (lf 128106595147913) (lf 9372081006510169096264) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 127552476479496) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 1107976775717404692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112709673787531) (lf 3277173) (lf 16778215492) (lf 112709673787531)) (node (lf 16174686383) (lf 9297996775047603634216) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 88520215658510) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028069) (lf 111060070252556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 221205) (lf 954870335466537012) (lf 7453232293481722200100) (lf 221205)) (node (lf 94905178124558541550600218) (lf 9298077842039919706156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 747687700647411745) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140459) (lf 78069889138702) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8191210140627843104910) (lf 8043708236831480463376) (lf 9224471006431507546150) (lf 8191210140627843104910)) (node (lf 1515697) (lf 9371864823832450269238) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1157560359734657128) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 8560199055398266290190) (lf 3326221) (lf 3326221))) (node (node (lf 101716168335497) (lf 8855274910680699322396) (lf 9224480033421971603530) (lf 101716168335497)) (node (lf 113813212455051) (lf 9371927887421373104206) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835899561) (lf 9002749773083725561864) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178821) (lf 909835981346619412) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 13355835527) (lf 3457359) (lf 90170288537626) (lf 13355835527)) (node (lf 24741897609229) (lf 9150666010240467468316) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 9372081016405773746266) (lf 114912724082829) (lf 114912724082829)) (node (lf 200118633070636) (lf 7453376393276635529224) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 1171471) (lf 3375485) (lf 137455329034356) (lf 1171471)) (node (lf 12685058213) (lf 8855401018067335692328) (lf 12685058213) (lf 12685058213)) (node (lf 981902380739748034) (lf 1107963582316724238) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69826975031351) (lf 7453223273088327909388) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878685320454280) (lf 6641512492847125954576) (lf 7453376408669798318116) (lf 972878685320454280)) (node (lf 12685107373) (lf 7527082325669036064814) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 1157559255793827878) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 6125012664882062114830) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125905424130181) (lf 7600842268271616311320) (lf 1108000964973576234) (lf 125905424130181)) (node (lf 179225630408775) (lf 8855401027962940342330) (lf 179225630408775) (lf 179225630408775)) (node (lf 14966972575) (lf 639585916695986184) (lf 14966972575) (lf 14966972575)) (node (lf 3473695) (lf 16509747220) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110510650499205) (lf 3440993) (lf 115459727441956) (lf 110510650499205)) (node (lf 26941189349415) (lf 7600959365160463040542) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448523) (lf 747672307484598280) (lf 14027448523) (lf 14027448523)) (node (lf 139653681889454) (lf 78074720927756) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 96217938911367) (lf 900827137522073616) (lf 1044919782924959770) (lf 96217938911367)) (node (lf 16577454263) (lf 9297942734051098345516) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 17248337958) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440295481) (lf 1098955282677317644) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120409073901723) (lf 8043492064049366286352) (lf 891803990382428198) (lf 120409073901723)) (node (lf 4228243487) (lf 7600896326860307644468) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855819) (lf 141300800766020) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 747675608032788494) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 96218610196615) (lf 7527028272577902870556) (lf 1126010965704917060) (lf 96218610196615)) (node (lf 40136939708425) (lf 7896161336625625464904) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 1044909887320129544) (lf 1777873) (lf 1777873)) (node (lf 3162411) (lf 945846087204503572) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10403045515) (lf 3244397) (lf 13556596778) (lf 10403045515)) (node (lf 3288719405) (lf 7379481348182792060968) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 1157515273583230988) (lf 5436465229) (lf 5436465229)) (node (lf 66528306159701) (lf 909804095509004300) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 82209907429036952849055752) (lf 1144021519011135528) (lf 9002920919765170602010) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 7896044227642150830124) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 17248977012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979507) (lf 8560235083095773691916) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 121508719730843) (lf 9371756716550672252944) (lf 9076689888258703278118) (lf 121508719730843)) (node (lf 516145) (lf 9371900851529957670964) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 945866981079924810) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 945833992576860174) (lf 3449251) (lf 3449251))) (node (node (lf 31338833158153) (lf 9371729701549977747484) (lf 9076897071433748742214) (lf 31338833158153)) (node (lf 1044949476249747592) (lf 8855401037858544992332) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528037642313) (lf 693629112224530440) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 115454224187412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 86321394720901) (lf 3252619) (lf 134153707094086) (lf 86321394720901)) (node (lf 11879653521) (lf 7896107275837910876200) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 738678859104550926) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205941) (lf 135249326424076) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5704458261) (lf 963877535123947578) (lf 9076545771971115532324) (lf 5704458261)) (node (lf 12819325083) (lf 8043708252224643252268) (lf 12819325083) (lf 12819325083)) (node (lf 14564384981) (lf 90170758561828) (lf 14564384981) (lf 14564384981)) (node (lf 140204578791611) (lf 1044913185855012878) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270365) (lf 9372080975723843518480) (lf 115454224400426) (lf 270365)) (node (lf 2105521) (lf 8855419040162426601526) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 1157562559697469558) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 9002956941965119864846) (lf 3440913) (lf 3440913))) (node (node (lf 128104984289445) (lf 7822320292945868685340) (lf 9076897078030818508882) (lf 128104984289445)) (node (lf 8634058124478226456770) (lf 9371927890719907987540) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506789159081) (lf 7305658325498614562824) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293509) (lf 1126008766681628692) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p36125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9c56b930d12c2108c21683e507ba0174032808f012217744f683a9145e19a459d929d25bd0ea63a5874f170e23f42778b7d07520032517c74d0e962e2418d85630ea22e14238826f03061d3c5c3874107021b2444388890eba1d7c3c9877f107e055c06d85ab024205a404f92d5145d2dde2e285c116ee17741f2874b0ea22e143a68b8926321d2c3a88b850e9e2e1c5bb85e114de01244b0804b13464c7498d85c50b764ca4216532b80c60032994c74b0ea22e14238874f170e13f40c08065262f037c988c77f0ebe2de63c4811096ef1d2c3a78b870ea22e143a68b890b8a17042dd838106f618543098ad716ee4c9c5bc842d00ca0224048896113da060c137856306364c4c3be875d0f26055c0ac9311262d4c9e3a5874f170e17041bd82d3263a4c9676289a296f31d2c3a78b8716f21d345c48667264a313c62885d50d154c963a5874f170e2de427a874d1712199c3a086c911121d7c3bf8751170a184c5bb861515ae17142dd931b085a4c4e032808912c2060c989532387424c861c9931fa466200a98ec2d105a629bc02589a2a63709b41378a6f0092258298cc61316ed4c5e090874b0e9e2e1c3a88b850e9a2e243a085c50b8216ec1c08375098a058c32e89ed0d92053444486150c261d7c56b8b770efe10b40448961262b09bc989c47101bd35862918d609143228c450531189fa046c4d1530fa422085a986c5c507020dfc04480f4a6174c1c1ca47538ea61e8c0ca5309871a4c1e4009305a4d60652981d283037149fe3d587ff90721ffa3d6c7ad24fe0e52452c88b11491e3e3b2878ea603158c18d8156996b32d435e8cb0a5ff0e4497ec5cb0fee4bee4498848a5f317041c0837b02354bde182828ca5eb17649294be38ea21d3c5f1861318294bce02f8148a5e31d3c3a586b0a5df016c006524d88264932976c5c50b82003c1f252758e9a1d2c38285430eb11ede3db927507414bae1bf836d0042007c12d52e980be0032973c29103294b963a8874b0b9a18da971c74b0b3a1722970c5fd0db54b7e13c819704114b761b186c725721fb21dac38507694b6e23d83dca5b34adc0ac52bf8b661d2c95f52d788ea4b041ee52d586da16cc0bb52d180b6025a397c5ab25a21cba969c5ab25264b46455883aa58b061c96252cf87121382962c56b25894b369578732a597061c19083450705262605280a313114b261388236a58f0d1c95a52c58b221722327c7510902193a634c1bf041131966328c690705483e2d985b507052c9e3a8864e933f0fcc22e498d931a02844cf47eb8fd60d8a51fc5cb241e0852515ca3f014a028c5154a3f947e028459352afa55e0d8a961c79905ea1d8c3f252c1870a0e9c00652bf88ba183c31c52bd80b6024a95dc765108d4ae63af8888a56f16ac3c988a310794ad60df825a9057228c41548438ec6210c2d552b38b5e1172958c3a700454abe3f488ab915a22aa956c8a30fa10f8e106802107c54aae14c83630fa2228c3f552a98a1a1b6267fcd0119fe0e0a953c5b707c94a961808d15857a0a32300c6010db5344e6898d1507054a8e0ac82990f2a1f4e44587d2a5430c9413c8382822f062408b529f8a0e11ec1f24d198e7218e268bcd171a320e0a94ec021001949261f69249042d4a6e2b684c49d8b062408e489b9072226a3d8c5cb0f6206da3d9c3871d891dee05687b310fe1dea94cc7350d711f7e45687dea52f18342e95295870a0eb2399c7430b121cca949c7430e654a464518792a51f1d24323836310da21bc3f7528d90fe225a945c5d90ba520c64568830a5131874597c7bf10bb224c42e4abda4920fba2d3c7d10fa61d743af87eb0f2a0d8c2d381588f871d3455e8b2e8eb306c43a8874d0e960dfc1b6860d0e0a1c1c28982e70c6e18e4217823d04b6114c3ac87c2901320e44044759995608643e3875910360fc466847c399d249f467747578eae1f0a943c23d04314a161228218a50749743d7526d8ea21d3c936475b8eb61f22940c7c9072249fe3ad8800a4fb0fc49248218a4f748ec1cf52798eb61eda93bc7b7074649d63ad880a8ef322543bc5273802206aa938c43324a149be3a8874f0c0618141db81cf073e06dc40488390f692e063a8874f0bc617945c0526d8bc617946055251a4a2172a40bc87f102d49ae3ad87aca4d30884933c19524cb49743df4825a4662092414c8391051209e4328826a4c7172c3d8c7b1112a212a930cd7b0952352a92fc10b1965497644987a28edf224c3b7525ba4860fba906d20d102d496601a80f2a4af038400b925580b20322929c74f0e9a0a8c346525190a22afe92383f0957b1d443a68abf1579493e208924d87de492e91a8390a4931f1c923c8391035491620883eea487206c2e5875910a1490602c801f001948fe1f8923d874648ee4028814a473104491bc3ef072a48d6409923391261fda918c74f0e961374358522f80b203840644abf8ea21d3430b861916692af655f861315791d563e087550f6206da655c0f7195548b60a68072a457003c2e8922980b2489e00b800ca44b0164006522388220e52910c2210329487e2e583a3243b212c402c89510091f0e3e18216a437172c9078218a43321fc3e152178f86194490ac757109b21342e5521389c21ac2908c5cb241f1f0c906c87f1099482e3e09209912a1ec2903c2c10d65) (ReplayFast.packedGroup 6 0xb4c27e81810e9a30943a085bb07020dec1ba83e30bba2f4404f801d0ec22fe42328339166e02fc528858b06320d7c1348b1925be2da433481070d92288c44281630ece04849ab43198e961d3c3a88c2325f226c416984fd030201943a0837b06da036c3bf83190ebe0cec3f743398e961d3c3a88c2325f226c416984fd030201943a0837b06da098c06d877f06321d7c19c87ef9112023c363869505851d865e8801d013e03641f185dd0e961d4497c89b112fa1d940c080650b8203040618a51166e0cfc131831901b611ac96d829886331d2c3a7875118460b4c27e81810e9a30943a0837b0efe1e043af876111121fbc36483630cd20c645b492df16312f463a5875112fa03643b285c506fe0db45bc92b5257d2de606c874b0ea218f4555c37f06da4ad23b2c00700021d443a5874f0b660e041bf837b06da007c0108179041a082452885d70c064b045fc80a318f903663a5875112fa001c00092f9136206040328aab004e09ac5e8933916f21d7c3bf80df01b2119404f8bf925821d925bcc0270e961d3c3a88c2305a613f40c08b7897a34be465380010036015c3a5875125f226c43a785c50b8216ec1bd837507b618142ea85d7055213145b4810b18051f6e0c0811301be1e263c4888b0efd1e762eb86028ecb1d2c3a885c506fe0e04079897d0b8211bc1ee8bd08ec71d943ed42c78e9a1d2c3a88c250636158c0bf87410b7616cc19d82c702ae1e443cc87670ec61e74454816d0e36160436e854d18310b1e19d874b0e9e1d4461182c70e9a309418d85630e8216ec2d981271832153436e87590e360ac444f9365915a1f5a9b1c5c107020dec007811ea66701ec03c933305314ade95b8156a6c321143c6535f877a352c2678d40a61b0184986533b86360562166c2cd0d9128be99d8a2f1a7a0f146a2535d8ea21d3c0e785e10c1635d29a2c60300761812542c7510e962a142ef9344950b1d443a58a8517a12fae2f08beaa6b71e24445883ea6b31d843c053578f3a05ba9aac8ad0f392296452882ca6a7044c624815890fb225443e535185561a9a9a7c05b25a94d3603a800ca67b1764346533b945e0f2c99d53358ea21d343a59335267a30929a5c28f0d194d2602e800ca68f1d443a6874b184a2df499a53458bca2aaa9a1c5d903594cde55885df266d359e6a584111acd2a162f08a84a6831d343a5874f184e1d4461285c50b820f945eb85df0052313a609c74f0e9a1d2c613869d182527b63a5875113d94cfe3a6874b0ea230941bf837504764cf630b8b1ca66b1d443a59334a6770efc6ab53398ea21d3c305874b184626c45558bd10bca4cde0168c4ea66b184c999c61916314cc63a8874f0b8a1704997c3dd0c054cb6137932988e2191a993c7510e9e181298ec69d19c5497e334925ea6370e5498cd27f03254c463a8874f03f618125f7c7650f092fae0138c4e85330a645be932c977b003c00642998e961d345f8875117d60a6498c491187361f4690e85ca85334bd43e881a30e9e1d2c5f7875117d60a6454885e112221d345f88bbd26221c4494b8d78a6231d3c3e881a30ea20a643024bbd8fa2068c3a7874b17de1d445f58299152217843028d748fa31d3c3a58bef0ea22fac14c8a910bc24c44009874d17e22d4c0d686690bb2175c6ba4299831a1d2c3a78bef0e9a2fc43a88beb0e820a645de84f90bbe185457c819716a619a418a82cd0d921f4444349af8e9e1d3434642998e961d345f8875117d64c9c3a5931b009626bc02489750e9e2fbc3a68bf10cd20a6298dc74b0e9e2fbc3a68bf10ea22fac9949311002601940c6874f0e962fbc3a68bf10b8a17041c0837f06f64c6c4ba80f300b24cbc505809b0ac60c6c0cb8b53059a4a8c083931ca54705fc951532fa6221d2c3a68bf10ea22fac0429318a6371d2c3a68bf10ea22fac98d874b0b820e041bd8b53263a0a663a7874b17de0b343a68bf1062a4c44009818d0b760e041ba84fd0532041c505816300b64cbc3e8c75d0fa20a52997c74f0e962fbc16689110e82221c36485dd07c6003214cc74f0e962fbc27e82cd0e9a2fc418a8183031a0a643e8875d0f0e043a1f1c5c50b820dfc1bd803b07c54cb63a5875117d61d3498c8bf0a65319a4993d31b16a54c962e2838106fe012407a531d823e26ba98dc1972633185457c53138bae1d443a781f10c094c461ba837f0e961d445f5874d17e2185411b8af8a41b172c90683eca61b0074006529d8722489e93f819098931e4c4518786988f1d844364b8780260aa25c2c37f06ea2e140d0800f04752e161bf8375001a2df40cb805100ea08da5bec37f06ea08ca5bac7510e9e1814025860295af1d443a78d751a1e08143054a2f9892311c1de8c4e9347004c006496186fe0dec105820d0022489a047c7510e9a1d2c5c48b85145e1d2c3a88b850e9a2e2498c874b0e9e2e1c97c89a305a606040478b7509f21d445c28ad716ee02244b0826f26224c4a5bbc5c50b7610b259dc7650f792b5e3a592f91346023c5ba802500524c344b04a6f840a06aa517c61515ad023e3a58751170a1d345c4808f263127b62e2838106fe03cc47ec0b5075302dc31e408f8e961d445c2808f14de2ddc012874d171217041bd861515ae4c344b080272649023e5bb80250e961d3c5c38751170a1d345c488fd0b8a17042dd837b0c2a)) (q (ReplayFast.packedGroup 6 0xb4c03b85dd0e8213f43648889111620fc0c08269122e02042dd837514f202fc58c83a517f6118c34584c1093a307c006857d00b616ac0b1855714492c6653c80bf0e961d342e08269122e1d3c2dd85b30d16174c260800d094a017402d860d0a9929e63c688a98b8217141ee478d8e9e01dc13487510c0501de3a6874b0e9e309c48b8081070217042dd837b06ea01dc0b1816500b61e34454811f136629e45eb85df189e00a44bf807f001929e63a6874b07021e341ba85bb00ee05940b1805b122e4bb400648a98f1a0dd42dd838100ee05940b1805b0e9a1d2c48b8bbc8f1b1d343a5874f184e020453c878d0e9a1d2c3a78c27010200ec55885e119b51e363a5874d0f1901de454874d0e961d3c61380770102006c58c4b698b8a17041ed48a98e961d3403b878da5f226cc3a6874b070217142e0837f07ca4d045eb897f145e007c07940778e961d344548b6b0e9e309c48b8081070217142e0837f06f601dc08f83e513662f5c9a085df145e25fc62780bf01e600b402c8ab1041e066c00640778e961d34512817f0e9e309c04085c50b8200945b482d309fa01dc2ef85e117ae2ac41ed8049017e25fc032826f08e24c5a03bc74d0e961d3c6138b6909fa0b4c012878d144901d6006807500ee2cde59b8b1c96d31d343a583810b820dec08d89b293db0b441698ab1009626ca4ddc86f0f1604423c6c17f0cba1d04364888f108a1e3408848a984d21d3c3a6934a84d317642ea88a913da26ec1344b378e9a1d2c040897d8c2e2fc2454c97d115127b63a6874b0e9e309c040837f06f64bb49b1800f17ae26cc1079336937717542ec874d0e962cdc00d89bb13da25fa59bc74d0e961d3c61385d501022c662e285c107b629e65eb85df19b509a62ec874d0e9e17543a58c27122e02042e285c116fa003458e826907b62f5c2ef8d0d044234ba134c0bf00ba09a2528d2ef02c5292e2ea85d2947b1d443a785c50b6611741d38602944721144fec8710c8d26ee3a6874b0e9e309c04083810b820dfc1bd80210036082c08e8ab117d626ca4d8c2211a1902fe05f88a996ee1d92443cc1319c51e6645481a1908a1e6205fc97d017e0e14443800d034226ba47ec8fd143a27f409989ba91fb23f451e8127174d25f61bf83750bb208ea49bcc6f19e6053465847f7870a112c20143fb8e9a1d2c38443f7847a18f205fc7f7017e1d941fb83fb0f2502fe2e285bb017d2456040874f0e962ec42f08a7891fb04b40928a4a910f0dfc1ba823a8fef0dfc1ba82368faf0bcc10b47938ea21d2c31b4339867224dc0368954867301a403589d681031d443a585bb07020dd4040833902ca288a163c2c700191d7e3fb8394898717042dd84c0867302042e285bb085a0a640408c5901021d443a5837f06ea01b411b8b18858f17142dd837f06ea018c12fc237017f10a43b2408f80c20032040c74d0e961d44612874f1846019497c89b1030213f4169808f16d223f43a58751010202fc48a800d0e9a1d2c3a893331849023e3a5875106ea16ec1c08081017e245419c800d00b6058c511805d0cba097c5288065058e023c1428cb9024a2eb219cccdf06721d843af80810e961d4412f8a51017e1d3461289150e9e308c2e085bb07020dd43338c030986003402d816314461e4c0928127175a3064142849d011e4c74607479399e61af467a4767996a32ca3b0c74f0e96481a3afc3392626020405f874b0ea224542e285bb001a01749a3875d88460a621f1c18126a50ac62e2838106fe02ec07940818e961d3c3a88c2325f226c400983e30cba0b4c27e874106fe003c1bd8bd1041e177436488890ebe1fb444287670fae17544d7825f14a20ce40d88081011e0cec15843e38e9a1d2c3a88c250e9e308c2e085bb06f60dd41f1425f8ec202fc3a58751122a003400992f913621d34612874f184617042dd837b06ea0f8c5bc92f50cba1d2c3a7875118464be44d882d309fa1d042d9838106fe0dec1b6800f17a2083c2ee86c9110e22243ae875f0f261fb4040828d02ea1d2c3a892f913620604032874d184a048409b93011445020619c874b0e9e1d4461192f913620b4c0c0874d184a1d0414281bd175a2cdc187833306c6098c12f897d01022c625e8c00f25f21d443a7933925da17543024b79a5ea1d8405f92f90ea21d2c48a874f0e9a0dfc1bd868d0baa003400792ed041e4ce247eca230ac6041c99d8c49021d1fbe3f683628ec30e0402c934e867302fc3a8874b122a1d8400687510e960e041bf836d00b2016c19c825b25aa2cdc52880a112fa01dc03a8765a66a0a623b0c74b0ea24be44d8874d184a1d3c61185c10b760dfc1bd83750026003c104933925da18142ea83e3898a0aa4601925f16d10ce63a6874b0ea230942dd85b306ea0db402c805b00ba321c3ac83070a9a328c5d686e9183109a666885c50b7633242118411053102fe3a58751017e23f43a5874f0ea2308c2e2838106fe0db40798019006a00cc542860b192e347412d8d2f048a2cda05fc0bf00320dfc1b6801704b6006c06cc7510e96171495f863c817f03643a5875112fa17141bf837b0eca02fc1348319041a06fc95f8b7886331d443a7874b06fe0dec30185cd0bae31a431c4269800e1d443a589150e9e0dfc1bd801d12c21e7410440bf81b2329c3a5875112fa1d3c61192f91362) (q (ReplayFast.packedGroup 6 0x1d2c1ba85bb070200dc008808702ca289404080d1006a1d3c613891717ae01442ef8205058e24da043c025010211c41378183007e0e5c3a6874b0e9e309c03280df0f0a1e043fa886f10221e2c0438bd70bbe13e41e64087804a00fc020874d0e961d3c61380810b8216ec1eb84c5180e13d403d8d750bc22ac402589b305a6044203dc74d0e961d3c61380410b8216ec2628c0700f612b43bf8d411a8a1af49188d4a80f732cc6568767095248c46574037806a01043a6874b122e0e042e085bb0b660dec08f89b300f6004c01b8c331966009c5588087262632a42628cad180e12a4657800d0946016c02e87590a99021e020874d0e961d3c613837f06f61d9c3b0820c806f1d343a5838106f6170408f89b3006a01042dd8087006d01ee3a5874d07020dec2e0811f136601042dd837502ca01ec01bc03714490236104860480f3096c06c403f80f21d2c3a685c5007e1d443a785c107ba02345eb879d145d02362e2874d0e9616ec216933f17e101ee62a8c3301a631e203cc74d0e9601e451285c506fe0e0401f80f312fe1d2c3a6838106f6170408f89b3008217142dd83dd098a2f5c6038029021230ca03cc0350e9a1d2c48b8079001a02340458b3680f31d2c3a6808100f201ec4be8b1c810f1d343a58917070216ec1ba8a50807f1d2c3a680810e9e309c01f85df17ae17142e085dd07b5011e020874d0e961d3c61387610ecd00fe3a6874b0e9e309c18c89ed063209b466d80470e961d3401f897f0306009404388450f06037c2d288730fea1ef4436886f111a1d3c613874107c62ac40258205136613f426186c88b4b02043a0864687c701943a6874b0b8a16ec1bf837503d20634216823b17e201ac58e40878632011c13680810e8227f203ac2d103cd00fe18c80350e9a1d2c48b83810b8a0dfc01f807501e1011e01280410e9a1d2c3a78c2701020e042e285c10b760dfc2d485a508e211a44bf8bf101e201240238089010e019455889b3163a2894168831707c600de08480368f1b32c4154829116d509b6040874d0e9609b41378ab1009225fa3bfc0410e9a1d2c2e085bb096a00da261c0410e9a1d2c3a78c270b8216ec1bd8375055213145b5866b180d0c6666d874b0e9a4be44d987510e9e182c1028cbd0e9a1d2c02085c10b760dec1ba82a916d60c64659810b006d0c661488ca68073117412d863c806b1d343a5874f184e020401c8bd70bbe00d466d4037898a301a01ac74d0e9616cc1b68381063205e4529817d004a02043a78c2700722f5c2ef846d0ea21d0401a860b12fe00dc13789b30c8e1d343a5874f184e0b4c27c877e863302043a6874b0e9e309c01c8bd70bbe0e042e285c106fe0dec079897f023a26cc0148c4f00871d443a783190c1500e626183a7115202043a5874d008625fc238826f03061d3c6138741004a00ec01c8ab11366178416884fd0c8e1dfe4dd886c89871d343a58bfb0986010c4bf8751070217042d9837b06da04740bc89b314a6028c61880270c7a2aac55844c38102118c3a5874d008625fc13781830e9e309c3a083810b660db4012803b02f22ac452985e10146191c06e826990e201de422878280870e042e2837f24b101063a6874b0e9e309c04087410cba01dc2ee804125f226cc16984fd0d922224445886b008600d4996897e806b1d443a783810b8a0dfc07980350066182a021c04300ca1d343a5874f184e197402092f913660b4c03b85dd0e8213f43648889111621ac3bf81810102027c05f897f016a02dc59c8bfb04ca118c32340bf84de11c406d40438e961d34020804312fe020413787410e9a1d2c3a78c270cba4be44d982d300ee177427e86c91112222c435932880870e042e2837f01ea005c078404180ee1774134865d0e9a1d2c3a78c270ea21d041c085bb06ea02fc020878d0086059451287bb13660b4c27e86c91112222c3bf84c3264a1812261c17f004a02043a6874b06fe0dd44bf804d04de11c410284c28f771d343a583750b760e040218165144a05fc03b80bf0f1a00942ee82690e9e309c1bf8047009625fc55882d10f76019c58e925304611eee040847104de17142dd837f06ea037c3c188450f7607a40c6823b085a1d92021c077017e1e3401285dd0e9a1d2c040874100ca010c4d9804712fe060c137847101be288c3c1404380ca02fc01280770bba19743a6874b0e9e309c040874103020b4c27e86c91112222c3bf8043262a25fa021c74f017e01dc3c682690ea201243024041817e009403b85dd04d219743a6874b0e9e309c48b80810ea21d041c085bb06ea003c4d78165144a05fc0218bd70c1611b427c8041007a26cc4bf82d304de1b24444888b0efe037c0338b851639010e3a6874b06ea16ec1c0800f02ca28940bf8011004a01dc2ee865d0e9e309c040874106fe010c01f89b312fe0b4c27e826f08e21b24444888b0efe130e06f806704762c7205fc78d0b8a17041ee8a790f1a1d343a5874f184e19741c0837b0b82047c4d982d300ee17743a084fd0d92222444587ed107e0604134808106fe02fc9938013135e08243b0868b09862c644438b89050a06f45d98b3904ca0ccc1b1830d061628940458b1c963302043a6874b0e820e9424e8bfb183e118c2be85ab0aae154c512808d17e129e63c6874d0e961d3c613865d07020dec2e0811f1366) (ReplayFast.packedGroup 6 0x1cb63a1872c8d8b1d1c36240df8306037a06dc18301b5044e0c08112821f060408741118302044238dc7450e351f3e3fa87ce8f371fd43cd47e7908a20823d0c8450f411dde3f387768edb1f9c3b6477590721dd23b5c8390ed5207e437881e8f9b21bc3e64833911620ca416c88b10591f6644587d8906f228c41b47e191461f82428c86510ed211e43f885e8ee721fc3b94841912a215a3b4c8950ed120fe4498874907b224c42a45cb90a2172a2d5c8470b5520ee42085aa8fe320fc2d547dd907a16aa1e6c83b0b550d8e3f8836285ab1f7416a416d82fa05b20b7c17d02dd03760c180dc8117022c1e6426d8b2209b25c8c74f25510b1e3a682c682cb062c0b24b89863e4b2205fc183017d2e0628392da8fdb0b7c96f40f5831603d2079c18b01e5058e0c3816281e3062c0784161830e0582201c387080505e60c2817882eb06140ba44a18712128224fc389093d0ece1c283b2875f0e141d743b1870a0ec2251c38909450ffe1c383fe880f0e1c20341198312046208dc189023510061c38400880b0e1c20247278e9a1c9a36dc74f0db51b663a786d88daf1d3c36b46d58e9e1b52369c74f0da505de0c281768e7f1d2c39f47258e9a1c92391c74d0e451c863a687208633062c18c40438312010a1d6c3850c760eb432083b70bcd079e0f383630fda1ee644587b896fb1c3c3854b7b8c8210bc31d47f386c616ac95d87f296f3088455e47e98fd20d8a5bbc3630fea1fca5b8c45916df007c1da4b6b80b2038404b4b378c1a1c32599c6410c712cae0eb81b8965310441c84b1d894e0e4a58cd311266122b643387cb915a1f2a56bc8050f492af63d18190909321242e5489ba4860fc42898abd094b0e24252481b9136206a55ec4c7243d2ac698f83a0955f48ec1f8475f91261d7a554d321073d2a8e98f83909543003c9774a9f8e9e1d2c2e085b324252a161de8a8189520e4a53fc3bd071929e63a7874b0d661ac415584c70f191dee3bd81ba94db175c154481190221eea535c74f0e9a2f4c3708bca87030e042e2837f01e6003c0784a698bc22a0a408c8110f1529960ec81b894c715042034a538e9a1d2c29f870491032194440489990ca2262408c69f1021294600d800c94830064006484f8e9e213a4d9c9b31a6528960e787b09447355c6bb84cf1ad9214e1ba836d0eb20c1a427c84f10a629942ef8a5e93fb2a8c2ef8a80936734b42678d288f171d3c3c589b293db088410b486d8822496a3c5c74f10da49b43c549bb94822cac050896a936721b45e385e114fd26be0ca87a38b964bec3d1499f933e3584678499f8a421474677497f8e9e1d2c0408c1d0bc22a9a4bec7510e9a020460b86e3174124de90487f8922f4bf41ca46f58dea225e90a8896909f1d443a7884e913b333444e8ce291531d443a78c0b0d362dea44ec4cf19ad21b63a8886c9113130434543f7885e0fda3bfc7510e9e1d343bf488790120e8a436ca9f24da2f123ddc74f0e96020454287bb0bc62f52429c5e10bc62caa427cb3314c6179459447c98f921bd43f3889c9097213c2e548118ea21d3c4088b8116de17845b848118ea21d3c5358a6d0bbe29a2407d26303711ef637186e124f91eee3a7874b150a2aba3dbc2e724351e7621783f08f1b49dc0dd478b8bbe2a823c2d26303751e0e42985ca8f03212c2e5477f98422aa42f28bce8ecf1bbc37480348ddb1bb437380348ecb1d3414c8b930dc22e42364c41119d91a0e32b884c8c8f089463045a9882e089423645a58c2a2e4a261c3bd072111b655e821687c72f945f0861515e1015e2e5921d073d015602b800100a90f860bf8109059e044a1efc6830ba50f3619581588633121414180f2859b0f7c2df83e0858f0cbc392426d88e6267a12fc47b0ace1722118c7490c8d059624180f082b3061c0b2411f84f608da08ec383053608c2021c2db0085021e0bf831700ce0562025c2d309fa16ac9ad810e8087141408d4035806a1d343a585c50b82012c00b801f07ba2f5c0218a2e8097021c025803500b20472025c00f0026012a08ec74d0e96245c006408786fe0dd45bb82370ec901ee2e285bb06fe0dd412f4047999a32fc020c7b7037100fe9138392806b010401f8c9b006a130a01fc03f070217041bd807b008e0f5c08e874d0e9626cc3a5874d0b8a0dfc1c0803f00f6011c1eb80f312fe16cc1bd836d02f2294c05080a316722fec1d292f1110e30dc5c48027058606f4558404b80821d343a583810b8216ec1bd83750552047c26184c516d626cc0438cb2808f01ec01a80410e9a1d2c3a78c27010217042dd837f06f60dd4154826d16d61784558820f0416012c02384c51366021e0858c0680f701ec043426d808235d4686874d0e960dec1ba878c810f02043a6874b17ae11b43a78c2709f200fc1cb85df079a203c422888f006a01043a0837b06ea0aa426182cd16d501ee3a6874b17ae0e042e285c106fe0dec01280f312fe00a408e89b2806f326c64b86bd194100d60c6803f00821d343a5874f184e02043a883810b8a0dfc01a897f01e600dc5eb85df15ae1e7403d403780821d343a5874f184e02041eb804900f62ac42f08d74806b00fc020874d0e961d3c6138081070217042dd8375006e021c0b28a25006a0f5c262807b180e35d46598c71021a17840338b6b1562065c58e40358e9a)))) (q (q (ReplayFast.packedGroup 6 0x172297cc6d70c154b8607c8db6a5bf1b5c30252db8eee200296cc75b04294b060ea8190915b22b412542ad909a486412282ad250910d600f8f0c855b03ec3c0887d24121de496081bb086a0abc15682f50fca1f843d088af02da1cc405486a103061d1c3f54785909a48643c28218a5ab172c92383f10a3e4b02963c63f0a021cdc2714cb9900a21f465c83a2a5831e042e587792412491c05681bb07e20cec28c92bb85ea05b43d087e4a56b09140dd483b855e0ab43f9481f8876207c41d52a98fa20e82951c41124194a8697e8b28a4ef181c30182e524db140c36b525f81f23f2a90ed21d0515496691a83eca4a707643d8524b844221fa913c84d048a486410a4fa381f23e8a3c2c7851b430b9c6c7c2ab051934e61ca848f07dd32be97b830505561a9c39480f90e1a144c1f784111fdd2df6112841716fa31b628983ee98b7091410a4c25878a0e825bec2170c420b9c5be479d87da1c7e21783b1076e2ca21fdc3e50b62138a17ecc6d109a48642e592470f0221f442088050f3a1834909871f01f6332411e825504ae085410c822505ce30946c786bd05fa0fec86c8d391e560ef42088b9287f7086c2ec928b0016001415281af03560a9c0e781ef195e0fbc28983fb184e0e0c0b1818b0126316a17ec60d1b1e1af4664825704aa484c17e8d39082203e47fe8ca71e01363e3528bad0556073c0e54d39a36621d47b142fd843618342ec928b0016001415281af03560a9c0e781ef195e0fbc28983fb028e061c17e4caf84361024208861718ca17ac04b8a2f03160e0a612c84d243218343c0887d199208f410a85cb01f6484c923884109121a545fd86bf0d7a32bc61290ce995f484c2448caf184b10446124caf97f6484c6a38d492495309691383ec8e3f172c92387ff099e32bc38f8c2507de147c2458395218d30962088c2499e30f2c6f14c2581f6431a38fd213195e133c3068849107e213442392190b96491c3ff871f19e20fbc1f6848b085e309410d82251a72004c1ca8ec29a7334e47618ed1071a1af41e586731b42363a91ec1ef034d34e669c86bd0ce60a3c0d78e238b9e4bba69cd1b325de0e342e783cb035607bc7114cf58d7a19ca38fd2130c1a4a2c00282a519ea0fbc1f68513085e1e4c66582fd85fa1c7a67ad21319e3104469e8d39249532be26385cb248e0ed42178cf0994f10cc91e83ec98db1e743068cf518da329c3c0880510fa332407d8257195e435a636c79d19ea18346538781109a21f490c8cc9047a085410d822518da173c00281ab037a4bda636c98d18d948ee17d828aa43f0a8c0d74303a362435c208851f24b50bf617e83028e3f1834386870b0e721c7c1c142a5854a07b49a14ca3899e46c491d85cb0ffe491c6514cf5a426122434a8cf50b96491c90f524ba5ee2e9c15c82bd053e0e0a181c303070548ee20891b0865f15dc1978158a43f487c913c42f244d33d61c2923a98db31bc6368cf4a477336466d8cf4a44f18341da83b10a02193c27187370c6d487e1f683f10822147c866521d8eb648561738216a427093c903c1eb039136860f78d61851e069a67ac60d25ee2e9c15c82bd0ba60a7c0ce8383049e0722679c34f02f133c624a83f099db1044254838c99bf034c0384c61844232c23cecc610f3a335a599cb330d41335e07c8f8c975b1a842f487290c82185c5d68636999307340e482ab0d4e1ca431f8639197b11dc65a4cb9885e1a9c394863e8d7f1a9415581cb039e17b42f483b70c2e2eb41d845a38d4e1a943a183370d7e0bd43ef87e10fd222bc2d18730996b0a045934c87882212ac1ca479d9092497442692190b96491c3c0887d100a088410b821505ce08f46588c870f3a31e400e80191ba20e841d183bd0866368263cc84d2432088410a823d1092497463c479d80421e740e6872926a1321e424925d0442213490c8215047a321a659c6a3166717a43948b32990f133c6588c8718f200646e84cb183c60642630d04104421e044268849100a486492e8215047a31846438ca701f6435c63c801d195f0e8c2198f2898c30884424925d18c132a615592f6994f133c83e4ca3978e0e52643c02118f307240e7819098d3144c3854c61832a31661478ba698ab1dd43e34c4984ae072261bc3b1076e0e42619c21507da187c11e8b7a986349940c84c278e3a1c2a612c2150c3e308e11e86410c75303e3d587c7181d307e2088c1da4960fb260cc7fb108e1882609c75b181f0644605c215039e08f40e44c078d7a300e3c0887d0d492fee306838525152fe6322821d0c3d2fc607c8f8e97d71c3c320861a97af0b9c10c4bd585462e9a5e8c5e70e52190431b4bc789160fba5e2c4ad0ce52ece11284170c412ec607c8fb6975b10bc1f64ba7860a0a2a5c9c433074248ec1f64b37904a0e52531c41707d9263600992ee93131ca435048a985ce0a3243fc21705ce21fa3cec60d166e18fc289879c9147088444ac84d2432085c4d7888b85ce222a449c2d70585222e147828a90ff0a2c43bc28f032921d621983a290df144c5be411d864a0472432c17f25b1012e0c0804a90bf0c4c95145a782fe169a42bc989131921560318a6287c313dc1f048459152020241cc74f25c1208616f92a08feb09e496346018e9e1802363c7470d8d1b0e3a386c282af05fc0ab415582fe0552398c7430e61) (ReplayFast.packedGroup 6 0xf1e0d681ab05360f1a152d31303e2175c525800b000a06b40d582a5064a4b241c185bd0b8e061c0c584230129133696384cc8eb34c742eb8f2b273613368a585cb0ffe4ea2218c0f91cb90f262548fd4878f0c9496483830b7a171c0c3818b0846025400585d2875b0a7c91d42fd85fa2fc2181c3ad060610c411e83c70792183498e85d7109a1e0490c8817108e48243c9875909991e4e00285d28eb3073c10181ff03720aac97b8759051a0c0417d8cd50705133630681ab043630cc208906e87934c7479583c91e86453c951884d0b9610bc90c8817108e1ffc5be8eaf245e4ddc70043c988664a8c8a743c78c1a4c7411e8f2b0bae354c6a89159048a08fc7b591af08224a8c42685cb0f0210bc90c8817108e1ffc904863b07de30cc5be86410436088c767861b002648bc2aa81ab1c42073c59483c9078e06e42be883a89930a8c90a4431a63a08f41818f2b0c1a175c42685cb0f02486440b8847101221f426484cf01f6133411f93b319720e8c1db8461055610bc21887930c7618fc32587290e721a8435d874709f21824102820325ee33ac20883bf07de30cc61c8515044620ea675cceb07060bec1464ca99e460efc6ce44cd8b9603ec3ff884d102e133469c90b2899b172c40484cf0f0221f4306823d074610bc31f872919521a9a264c3ad0b961ffc8358c871f290c0e1d6823d263a0c0c42685cb2432205c42387ff16fa18342648d37099a0914922842f103e34ec217860d16523b1c92ad25501ca038c593863aa48b4a8c83744cd9a6e1334651c78110fa21042e58809199207240e781ef1946378e9518e15078a0e7a69bd1c11a6e4a8c2198f7c89931e0442085cb0ffe08f48eb8ecf235e4a8c21784c9039218ec0e781ef0c8238841e585ea9a770ef41e28ec7245e385269bc5cb0ffe470476f8bc7254610bc9174ca3885e0e6431d86410bd52f1e8e093771c59207e7be93751ebd13362e587ff229e4dd48b544c9a2b209147b5922f275e3882206c43307d90c0e17e8bf1048a08f442685cb2432205c423880916fa4914651840d01f60c0c1d083a3085e13241de83c51d1248bc6f044c99d1e43349178415877e379a181c5cb0ffe0c0c74590c7254610bc91793af1bc510364268817099e13242668303178e147c1f783f1082a10442068d371a76207a5e3c5cb0ffe213440b8e8b218e4a8c5e383cb085e48bc6f14ca3909a486440b884716fa172c404931d0d2a017c65193b7074610bc0678171174e4bdc14d82c2a76f213490c8817108e2df4651878110fa183498e93b7174e4bdc15182ab0d4a1af407c8ffca76f1e0443e884d102e32ba651c4cf194641ac2e587ff109a205c9518bc7085e0f2c6e8922f1ce92f1e2088bc7071949162e58809109a205c17e8bf1048a4edc92284cf074203ec79483bd1e4549167928f5b0a3e49129dbc84d102e1e0443e85cb0ffe202417e8bf1048a18349dc93b7074232bc1de80f91ded4ee612284cf276f34e47ad53b581f23bfa9d9c4cf07410eb696383aca75b11dc1d852c7a73e4c72957c385085e11641f893ad0a3e3c8a69cc4111a713cae0f881c8875b3cac1d64989a55e1cc21d6c23d263a1a543068bfb0f02210443e93b30362091496393311efa3dfc95186bd085e0eb431f84c713114ece98e8bfb0f0221f442085cb0ffe2134423860d27661044951842f07620ed431d863f076e131c3208729071a1a84664861b0cce45b29d9d14f238202748e153af87962ca290ac1af0516086c90a4f2b85fa2fc4122823d275e3caa9d8c2a305113cae98e869517f64b1c9d88411254621342e5842f102e1ffc1d883ef076e147c1c684a91e554ec607d8f22a75f091461b823d070a4c7434a92c70b9621349239219108e2df49d652c78c1a11641d892c707694eb64c68e44a7570a0432753a9990e3f329d3c14b00e54e96409923324454e8e0099224a74312d4911539f8bae4e6a9cec22500e14e6e1c29296a733175c10283d70c0d4e5e1128cdea5b34b6440e471f8e3e4a8a9cac56f0e4d4e4e2f9863a813b1af46594099813a000c04c5391894612842699336a71f1c3438283230e4d4e360de860aa71707ec0078052a7131cdc273538786521c9a9c2c62d0c154e0e16e86d6a7034df41f8537f88860f441d8537d8a26128a9bdc42f08860e941f883e50a26141c24f5379897a128a9bbc3bf16514dd61de8b28a6e710441ca9371896a3efa2f3c3b5076610bc1db83ed0c2e179a9b7c3b7039e4a72659c1c9039a073c1558cb28eaf1d5c3d353518e520aac3514fc181ee3f0298ed31d109a205c9b7841107de144c2e587ff26a14dbe4519038a6db03dc7dc4cb9a41232e40dd536b89ce129298ec8a326392df63068b7c997308f465c536988224d9e42685cb102e1ffc9adc3ef26af144c9a85353898e0e829a8c4a3094e0e5261bc411186d4d3e1e883d5266e129425184d9097a172298ed31d207d30de95185cb085e1ffc61b534b8a86128a9a3c21726830b9c145533f886649c499683a2a67710bc1d183f1265b131c996533987124a5a99bc52b0a6a172299ac50109414cce2b784a2a663453c1228f5ea65b144c2525329909a172c40b87ff1a714c9e2478394a64b038c049531d9146335a35fc0210d7a1afa98bc4a920fd4c56127931183ea0722980c0f91f254bee0a1818702ba)) (q (ReplayFast.packedGroup 6 0x138a61cc81707d92f1e66d8cd907052f1607d80f91ddd2eb645087ea96fb129c9be4b338946129427f84c50b5a139a266c245099928961f7812d00e51f9e62a80728f0b131c111c4a7094102761118389263a183404e86678bae174a157ce63096a3b9a04ec09d04460abc426921904321e14173878110fa172c3ff884d108e205c306866708220fbc289870d0e161ca4387861b094a128c26384a70d42177c1c64667a63a0e24306928b05ce1e0443e83ad051a0a2c16b86bf0e961ce433386bd22a6351c90983828fcb129c24f45e78a861292157c2af013a1e12157c09d044618341c4931d25160abc208884d2432205c10c83ef05ce144c38583ad0bcd1a96079809688631ce416142afa63a183404e91512426213490c8219055e095439c84310b4718fc23b8b26855f35146a182e7075a0abc145409d84460e2498e85a3109a172c90c8817108e2df404e801300221ffc306928b1ce64ebc9118d97096a360a2f3d3950945132621783a2813b213440b85cb0ffe207c98e83890c1a4a2c04e8245109a205c90c884716fa1e0443e85cb101208f4512800d09923c3402c8ec31d961af42f386678e521a8435184c705561294380828c8bcf4cec31f44c9a63a0e24306928b013a09143c0887d1082213440b9219047a13247b186bd0fca0b9c10b85e7098e2ccc0d986a48993183422c863f0c760ec439b873902ea193c14180cc813b213440b9219108e2df42e587ff047a18341c4931d013a004c00884c90392067c2e944c99d524ebc6c4409da63a13243c0887d0b961ffc4268817047a183404e841125460fbc21785130c7e12942518729098e129c66486a1071a1af41db83bd0762457204ed31d071200341d684c9109a205c90c884716fa1e0443e8841047a183404e86672426072465981ed254a1af463280591ec5199e75480591e7d027698e84c90f0221f442085cb101208f4306933f0fce199c04e91b28fcf4c74306884d102e1e0443e87e720951f963f29351051928961e385e91c89132642692190bb21322333d33f2295168e11185a30c1a0e2498e928b109a172c90c8817108e1ffc5be866700263b9c76493a11cc5199e122884d2432205c4238b7d0b961ffc333881f88224d6a333c3891d9248947b045a384464c74306823d0b46199c4269219102e211c5be878110fa0e242e9881f039233240ce84c705161294289870107e220ee217863e903f45448ad8eb1254610cc21792551e89199e3c0887d0b961ffc4268847102e1f9c8a8917108224a8c217863f0c760ed41d887290c82131c1db861b0d42199c1c647e7839233240f787e7098e4dec1d947e78c764eac1d847e58c1a18fc31c870d0e0e110c295871f964e0dc439345e987124bba2d1c60d08c70e2494543c787124ba2181c0f71cc50abe14d8382854b0c94138838284470abc306822306064c741f384630bae17a498a81f126263cac12b8255054a0f1c0098011109a172c3b99219102e211c3ff85a316fa488c343ce61096a3b822f4c5d7229e4a8c42685cb085e486440b88470ffe08545be821b1d5e004c0d582051c022ca41db83bf076245622d1cec71c2a3d7c20b939688c718341118303263a168c0e7884d0b9648643ff82150bd207bc23186870e3e4a8c9d78e21194610cc12b881e8e3f172c3ff8687101246bc6518de30866095c7af4687978e475a231c78110fa21042e587ff109a205c5fd868708c6470c9d78e2e8d0f172c3ff871f238117a63c0887d1082172c3ff884d102e45ac8a78411254610bc2f484c322b117a63068bfb076a45b4263883a8b47088c181931d109a172c90c8817108e1ffc10a821916fa086c17385a30026004476f8d93275e3b1a2d1c849107e1e0443e860d0356069c2ec828f0b46484c0e481cb04ae095415582d70bd21afc39486870d461af48e18f7f23b21e4e21992a28d7f1c343838569270d1a1e39486350d4e131c1da45e9a38235ac6b684110706496c1948c688b4745ac8b6914f0d7a1044338886f24b5118e35f86bd098e179a218c60d04aa346217ec6bd0bd9088e11182af86061e12156c6870e15088e111830305fa4c7442685cb2432202410a821b055a07c410284cf01f20e847e583bf1b650ab62eb860d0f2606aa111c3030862088c963931d0bae21342e59219102e211c3ff821516fa086c15680131d86321c72e42ad944a06aa111c4310c1a0c0c98e8bad109a172c3c088490446486440b88470ffe210441f821504322df410d82e7055a0fbc2898a25055e321c23180131cb9118e0d3828f0e161c3c7fe843b895219d2157d1b11d8646cc00986bd034e3fa41478bc4855b086c20886190c2e46c476191b300261af42f48671039e3582111c30308621b744269219042a086410e8223055a088c4268817108e1e0443e860d0b460fb41f7842f0a26146428f83b5098e0b9c36e870d0e161ca438786a70c360abc23182f508761f9c3f245a3844608744269219102e211c5be878110fa183498e8411255e0ed426380fb05ce1b7461c8d8f0b4530e607d8caf21990ab6426921904324b5421783b5098e0ab2619c6bd0ce12eb6306931d0bb24a2c00284cd944a133241dc6bd17591d6623e8b26899b06ac10d8a3e8863183498e83e705fa175c3ac84cd262a07c4989825527360f1c009884d0862486440b884716f9) (q (ReplayFast.packedGroup 6 0x5be3a885c50b76108c424923317c202043a7874b094e4abc3588bdf0d320e546a5413b81021d443a785c50b7616cc60a8ba917ce153409e813f0852048450f8a4d00ca0d0c2c681570f224d540b6408b806e1c440cb87510e9e18640458b1506fe0dd411992f502dd022e01b819701021b8436e85bb0b660dd41b6808b02421534183897c8117065c01b80810116162409d80811aa234fa09dc5dd032e00dc040808b0e56359c388874f0e9a17042dd84111a8e35949188888811700dc1c0863309f2119c38a87410fba022c948813a8c6730a42088c2a87031b24677413b8dba0edc0cb8081006e1b8438a871702761c442ee874f0e9a0e041e584111a8e3594625868b00364abc1d9438181021d443a7874d0e9634fc6a484170d16055c95786b1142a1a646b3413b8ea2285c0ab841d082e34fa045c0370e2a13e43a0846710861c440cb80810dc21b743a885c10b7616cc1c0808b0a8e359c34c84e31811022e01b8619032e020437087510b8216ec2d9837b06da0e24319813b027a2c3c6b3869b0d322dfc60482c309ce0084045800c8c6700dc388819701021b8437186dd0ea21d3c3a6897d1ace1a645cf92af0d162e6c1c58d488703223c45a80810d2a1b141ae9292806f065c04086dd0ea21d3c3a687410b7616cc61084f9006e151c60b8d390ece15fc4cf88491756048442e861b0c3a119c2a983810d2a1d7451081370c66293a3aec17f062e01b495b46338e8205f41a192d287031d443a685b301021d3c61085c11ace1a642718c0c82df35942088d48806f1d343a881971226174c2ee83b70efe1d7436e85c50b760dd41b687c317560c1c01b8a2f0fea10a45558be8806f1d343a7875118420edc2d9837f06f60db40b7820d041e008497a83b108b218cc0bc8381006e323459a416f82421d443a68081076e16cc1b6802500360ec422c863302f20e0459a8a4f12f60d042c6846f0142098c0b747c38e9a1d440cb89130ba61b742ee83b70efe1d3c610875d0b7616cc1b686ed0ece212460b885d0a9a186c30e840904362e14635801b07660ec495784590c661a2c0bc83810f8600dc646ca4f014225ea635c21b08120edc2ee837f06f6083401083b126b618cc10887c2970b0edc3bf85dd145e2aae3fa8d47082e31aa3fac00f245617a455580d88ebb1d343a889130dba1d3c3a585c50b8216ec2d992310d62174c3ae8bab0dda1d9c4248c1710ba4abc30d8c010716351c5178d3d082e49c4635922b19191d763a7874b0d6648c41bf837b06ea0db41838761050a082c1068011035e08dc2f4922b0fea03620cbcb850eba065a683c5cb248e1e0c3ad92868ebb177c30a87110c261d74683874f0b8a16ec1bf837525ea08cc2118af49a0f378c698475d8b8a16ec36f875c832f2e142ef874f0e9a17142dd8aad032e185c68352878ea21d2c1f683ef085e1d9c943863c832f1d3c3a685c50b76065c683c42317d9065e208874d0e9e2c6c1bf83751a0e08cc6938de3032e194c3478d489bc71e0c426875b102e378c1fbc7510e9608541fb83f0a6f710bc31e4d07894e341c6a486530cde4dd641f88489a0f1d343a78b1b06fe0dd43468be3832e08ca5c2c5df0bc61b741db85dd0e9e1d342e285bb1a8e34fc21183850796312c00d83b3170a2fb430b838b180a4abc60d8d390f06212c9358851032219bc68392f51ac92e1636e874f0e9a1854388861315ea359414c86e117c64abc5c2868e8f3f1d343a5937482df05bc06e93590f3d4dde0eb81b6a6eb1c14383851305ce49f29adcd2707963112556c3b70e9e1d343bf85e30bbe2ab29a8c1ef03554cfe1488192a677087c9735307a4661efa96cd29d19f94b560de86b2a58f10bc3c652af8b7616cc24e854699d34bf41c6485ba4f2216a655ccab19d149ee0ca8bbd85560a3c1444baf8e0e1c14182854894ef4b641f6491594ee24524bfc2a90515245648a876712fd2a9600d8bbc94ef1d443a7874d154a1d9c3708bab175e178453b4aa58e9a25f493d85e1154a1b8c53a527b8e9e1d3460d86e3174549562048c1ca48b195c6a5522f8ec248963a8874b06fe0db412d84530c6d35c63288655153e35c290ac1ef145d46c635e86a0a2e31314250515da60e0e428adc7510e96112c31b47c98f9208623e2c8990f893f5632a84a909353d166be86510caa35fc9188d729e873d146bf92311ae619547a14f458ca23d0e97a8d7c986330c410b4e4583221eac72287a69e7f491c1f74381870a17141bf80f101e60e0402d8a509ddf22843ee407f80be050403f80c49dcf4bf41c94ecb9d961a9a351c6a31d9722044254e45a48e48641f88de38ece085a6cec6bd0d45365e6b684a91ae9363e01082089b1322ac9494d6ba60606426b1c781108217b26b0d27b07d9354e0f78c4e9aa31b7c37092509a9f486410c4d479ac6353c1de8d3e9a8735746a683bd1af134ee36f884c9a731b9437580349a6f0dfc1bd837506da343467f83bd1a0931ae1bf837b06ea0db46378c6b077a3192627c01903912af610f8abc92c300744b04aa3877a2a8c1cf4c439a6e313c0eb8c429a6f07540f18d1c9a330a6437083ee99d70b7436c4cd98aca1532664c32b046d32e601081cc82ef0d4c0bb4cb38a0e13fc94a4c8f908e2132646cc8d191e1722657c4cf0745328e00881ae98d3173c0064c558b32) (ReplayFast.packedGroup 6 0xff454f89b31a660e8c40487b70cb2172a056c5e3032101d62e6915b00e90206334875280eb0ff454f889d0f6e01d41fe85cd0ea21d2c31c8a9f1ab6196411e874d109a212c90c8827042a086411082e71a0a1c1c2ec8d5d1a7a35643b38fd480eb17343a8874b0c7201d43db83fd0ea217142e085bb153e020405684cf0442185468885d90bae0f6c25f926114464d7c5e040ad810216cc2e083fd153e137c3db85c50b7608840568d110bb2175c1ed8d4b097e49846bb83bd177d02b63a885cd0f6e1d2c32c8781100a132431b40818b6617041fe85cd153e137c11e80750f6e1d443a5863708a610bc10e84cf0996328410a87c124321de405686c902da0202364c7b70e96184c0b6829907e62c4c249884c82db1edc1a19293116a1e8407d816c843b1d2c2e687510c6e08f43db874d16122c343098aef07e61c1458386e11afe196451f40758e9a01d41fe85c10b662a7c26f889d161501d61fe85cd0ea21d3c3a6874b0b8a17042dd86c90efe17642eb8d4507b612fc6cb8bc30c7208746028c0107720efc5179225046207bc0d88873153a2cec03a477f8b9a1d443a589b10baa18e42e6823d0b7617041fe84bf0f6e1d443a6874b06fe0dec1ba836d0442343c67f86370caa12a4600861717b60fcc3828bfd0fba1d9c90d46c98b9a1d443a5877f0c6e18e421792250d9217742e285c107b621dc1108d3690ef00d43a7874d0e962f4c2f08a83037a1acc5008b728d93173491285dd0f6e0ff42e285c10b76176425f83db0d92177490a8aac8d9300d43a7874d0e962f4c5e186c90bc2498496a8a828eff17343a8874b0c7217742e6922510ee28540de8b690efd28563a6874f0ea2308401a874b0d662e0c500c69b1347088468848778bba1d443a685c50b820f6c5e792150efd1ede1fe85cd0ea21d2c8ad86370c723554217823d0f6e21dc696837f06ea086c11982150bae06643e08d6d155a20141cf48778f6e0ff42e6915b1aaa1d2c3a886371a5a18e411e842f10ee35c451f82211a12175c6a08d6d12f70ef402b48779a5a35543a685c50b8225ec6b785dd0bb20f6c6a08d09077a088457447b787fa17348ad8d2d1aaa1d3c2e285c106fe0dd43db897b1ade17742ec823307b6350468489a3077a0884309887725391ede1fe85cd22b634b43a8874b0c7208f43a687111ae235cc3db8706934734b46aa87510b8a17044bd8d6f0bba17641ed8d411a120ef41108ae4933f144c379497b9ada17546b7496b908e187a489c0810c2600d2484cd790baa35f2453c017078d0ff6972896b07fa1734453891114a6173c2e085b306f60dd41b68909013e0c1c22580d9244a244c145828d09ce070c250800d0d120694154496b8b9a229c97285c10b66101403084a50896036491784e69223018c2a08404914f4b942e687510b8a229c4888909013e48bc95f49138ea21d2c3b092250c71242648492e49223229c2d992e507e617049b5490988a631f2453c5cd22b5169630b85a48e1308cc049439b88663582048ccd1012200dc2ee874f0b8a17042dd842307b60e6c26387091a92104414c8bb90d324bc46bd47098b8a16ec21185c10bba0f6c3a7874b0c8a10444538d270e1219443588d668e131d343a5884d02de4864289821705ce1d9c384813a873700dc2e285bb084617042ee83db012233444848389122219142088d3d1a4e229c489839a914f1d443a688a69227194c48985d287371e040b7880507d20e6a322c7510e9e1d341bf8375176e2eec5dc88890cd217845718645168924461c485c10b8a17741ed87510e9e0dfc1ba8d591a9210445db8bb911122e4c2f08ae3193629ec119823700b225844d149098b8217142ee83db0b6624246a4841109c22ed2484cd710f02172c40287ff074235546768d3c8123331401b85dd0ea21d342e285c10b76024421183db1112229e30b8619179d22263a8874d176e18545dd46438c2e25f2048c0910e9a33443a8874b109a378c90c8817042a085c1fb823d05ce144c31e8709085e04ec90640918bba17142e083db006e1d443a7874d0122190c5e988a7179d190e3a7803719a2222445386130c862ee2444c7510b8a16ec2118d3d08222eda048c0370e9e1d3434688891222197466887510122229c5e786df0ea224242e98643176e244e306813a914f00dc3a7874d0d1a0dfc1ba85e1114e2ba45f18a82914f1d3c3a6868d06fe0dd4309864315c619165f18a7a8c8717142dd842281231d443a7874d06fe0dd45e68ae717a6190c32282370dbe184c0328bb901220224500896b0ac60c6c38d889f114e22ac9ac872d01b616145c949118ea21d3c3a685c50b761a5c5e68bd30c26108c5dc48898e960dfc1ba87bb17c62baa43bc5e115cd1b2634b86991221065e93a8196806f00dc99c80370c1a065e3a6874b0b7616cc5d740378d920edc01b939b027635a43a7874d06fe0dec1ba836d032e10bc444920d10263d0c7a2925d1a261f7443b868c832f1d443a5819691130fb46b447f580420eca3eec37f06f60dd41b68d13044234d23e1c7c319fa089462f47c3844208ac631472b80d24ada364c5dd006e350a319c01126a1065e1d892eb0c7905be3c185cb0eb6491c1fb413b9ad210446a6408b8822349a01bc74f0e9a1b740cb8081006e1b8c37086df0e2a1c5c388808b027605bc92d868b1ac9))))) (q (q (q (ReplayFast.packedGroup 6 0x6643a8874f1362181403dc1bf01b100ee023819900ea1d443a7874b06fe0dec1b6825b011a131c03d803b0c0a26c404892f10586268c40883a70c7900ee03a87510e9e0dfc1bd82090076082a046c07b008e066403a87510e9e05b4048808d268a26c201dc03b0c0505b61bf836d04b61d443a5801b02da023431e83ab25621e2a03dc04706fe0db412d800100ea1d443a5837b03561b04023807986fe0db403c404783320024000800700ea1d443a7874b0b8216cc00e801f002e024404681ab039e258403d8603076e087427386b30556011a10ec74f0e9a0dec1b692f10586338c4228ccd0742202430a85cb006a1a5c608408d80ea1d443a7837f06f602344d8407b843a005c00f80750ea21d3c0048007000206ac4b08603003a131c978889d033233443a5863d085e02dc25084a51702144c04b83f10c8e205403d92090dbe1a7c0dc46df844a31ca10ec01f003a131c978889d002e01d43a8874f0012001c00081ab12c2180c1bd836d0586066411e80b509422e0404b8647051a0b9c3aa821883330024000800700ea1d443a785c50b8206640d5821d003e005c9978960843b01d4000819903561d443a5837f06f6087401092eb0d83006c10683e3947a18f20ccc0750ea21d3c0cc83e3043a320401092eb003605b467c8c3d0c0a091468681d914a90f8e03a87510e9e0dfc1bd801d003e005c04882090c0a34320ccc0750ea21d3c1bf837b06ea0db41f1801d003e005c048820903310f8e03a87510e9e17142d9837f06da087401092eb003605b40bc80f30c0a310c513894114aa028463e421d80ea1d443a7837f06f60dd41b6809101b2096c0df81998c0a2f1a09dc0752735030e32b85ca81032e940928a1a80eb020403a8cd0810301d42e285bb084608742e6874b0ea218dc2178639047a1e7c0cc808114ee0fb43ee881d0eb608643b386ed24b5020610e85cd0e961d4431b842f0c7208f43cf807502760dd41bf81990466087406180810b9a1d443a58639047a18dc21780750e9e1d3415883e30baa104448983811a8a34043de8e2304424bb458b8b1b0bbe2ba2334c37f06f6003c976820f0f750f8e0cc874b0b9a1d4431b842f0c7208f410e837506fe08cc3a6837b0822244c6808d490f7a088465682a905222b3a158c52305e649f20ccc21d0b9a1d2c3a88637085e18e411e879f018602042ec85d700260ac40cc80750b9a1d2c3a88637085e18e411e821d0f3e04ec04080c305621d3420889131a921ef432983e3182e185c6f143e38822020403a85230a3a0e042f48d40833317343a587510c6e10bc31c823d0f3e1d3c3a08a7707da0a6410d8813103a21743ad821906160cdc0cc8c2d1af235f45fc80bb0afe1cc445b8b770d821e845f3419985ce1d9c0cc42b180ea173c2dd85b325de153210ec0810562004c10e42b18102349c2e280750b76108c04585cd0ea21d2c31c86370b8208740079363056231141f186df0c2a26ac4b88029004e22243348a8c8dbf1d2c2e687510c6e18e415885c500ea16ec211874d0b8226b44b98029004e222454786698bf20f921f1cc4506ea0dfc119894f133200a401392d8843b0204655805b18d2030e2e687510e9618e431b80750b8a16cc97580c308b9067e329925a83331d3414c8be50dc61d92040c5cd0e961d4431b842f0c7208f4040879f0e9a1c1c1828caa81771d443a683e2810319141ba837f017608ec03a85c50b7610a43a585cd0ea218dc217874f0e9a0dec1b68199033e344c63a822b07da2bdc57a80811025067e38880750b8a16ec214821c833301d42e285bb08520a641ba837f017608ec2e687510e9618dc217874d033224240cf8d0d18de08ac1f68af707d7205c69d419f86ea0dfc11d80750b8a16ec214874b0b9a1d4431b842f0e9e17546878d4918e208ac1f68af315ea204c92e923303220e441db935c833302ec03a85c50b7610a410e8199033d08761ba837f04761d343e18af6833301d42e285bb08520a642e687510e9618e411e8637085e1b843de83eb102649741ba837f047601d42e285bb08521d443a78cfd0f862bcc57a85e1032102ee03a85c50b7610a42e687510e9618dc21785d90bae191414c80bb033235d46be821d0dbe48320ccc199017601d42e285bb0852191410e8711033f17343a8874b0c7208f431b842f1a6a31d41128a76833319142eb874b0b9a1d4431b842f1af2194c90640bb8c8a175c2ec80750b8a16ec214874d033202ec6ba8c6f1af21c4457b82251a5d02ee0ce81990c8a175c03a85c50b7610a42e08a15017607bc1f2819e8c8b0dfc1bd837506da105c2088c64833f19a432285df0f4102ee0cf85d70b9a1d443a586390c6e17142e0837f06f6083450f8459018602ec1ed811b009d287e1bf85cd0ea21d2c31c836d04b528560e785d90b9a1d443a58639047a18dc2178d4908220fb440a8813241248cc9d78c5103de06dc68f4a01844226ce208929c90ef003c5b54827a48e1eaa3dbc84924ba064a3d0c74f0e9a2fb430a8af48cd31d443a7874d17d22f9c3348b508eff088469846c9a5721fc2265c02103950ff641e8848843b1d443a7874d17d22a3c2f08bec82db0dfc1bd801b1b1d01d62e6807506ea0dfc11985d7033217041fe85c50b66456c1ed8a9f09be22743c58cda80eb01d42e6915b1a521d2c3a88637085e) (ReplayFast.packedGroup 6 0x18141bf860300720f5c1bd80350122082201dc74f0ea201d401b860506fe180c01c83d706f600d4104803b0cae03046808c791a4d022e01b80350e9e1d4403a837f0c0600e466884110e22022c2e285bb08460a6437083b70dba00ec3a68375046602ec34584a7255e0e3c1da87fb085e30e2045c0750ea21d3c30183b70c0a073c687877f253900d601b931325ea022c01a80c1806e334432b80750ea21d3c30183b7254100d632b874f0ea201d401b8605039e180c01c874d0e96352468d8711006a1e043d89209047a06e431e869f0d360362045d2f5006e4c4c2e285bb0072108c03a87510e9e180c1eb86050dba33443a685c10b66022c6a58d4924621c442a384bf1a8214745f28c1718362ff430b866b16221fb45b2408b99a200dc2ee80750ea21d3c3018605039e0edc2e285bb08464bd4208808b0b8a16ec01c8037084601d43a8874f0c060f5c36e8cd10e9a16cc6298c5124621c442a38c4d011b14745f2408b88222ca43fc87fb0ed2205c018802f1a321d443a7874d17d22fb416984fd08e209bc3638231188e223201bc08d0072022c9188d3302da02340608075006e33443a7874d0cae34c43458d27094e1044674416f83b206da0b6c08d0072022c91880c100ea00dc3a7874d06fe0dd432987111a661af45e987811096210442885ed1866073c147816d035206b4976823682db1d3c3a6837f06ea08cc67e818f163503661d28c1081830234697408b811a3344696865b0a3a3344045925a811b023469c8cd10182191468340c18b8a16ec211808d0a261d9c66885230a3a1b7401d80c1002603643b2816d0bd20e020b6c4111a8103062e285bb0846336c0468d390ece01d401b86dd0e9a0dfc1bd884d0f02486442082170182073c10785eb001e169406cc039070a00ec1ba836d25de0c1a060ccdb011a144c03a80370dba00e41c2803b0ea21d341ba836d122a0c1c02d800d25da19a453586e114d22f3a046ccd10dba00e401d85bb0b6602342a68547246203046b38657109a205c1f8842f0762191497685e8818300e49188cd107de20743ad925b0cae194c3768d7b042e4bd44d1408d99a21d342e285bb084602341f7829907d62f92046ccd1011a10446a0865b00f205bc173864281231d846a5408d99b600ec36e8cd10c8a01d401b8091011a25f401c92310822185c9228de281231d443a7837f06f64bb4007801317962f2410785e113f902361ba836d0bd20c1a03cc84d008f4a3490c8217008b1864379403980ea1d443a7874b0122023401c8d571af2011411e863d085e011c40a8817100a0e8c26386b10d0635da023c751008a08f43a58075012200e431e842f19a2011c1f6404580f201d40488039011a35e40608075012200e4697808d1af2086402286ed248503063a7874b0f821d6c90481bb05561acc6bb807b8cae1e0a022ccd100ea024401c8d2f011a35e40239286807300e403d804480930bcc10c403980f206c43a8874b0b8a16cc1bf836d007101161ba837f046601e40d88075012233443a8874f0b8a16ec1bd809f008a030430280490412009421188770c8a1f0c55b894f15e60994238823104d20372060c04500ea02443a8874b1a5e26c49bd8075012202346bc8d2f19a2378c376804724910116046807900ea0244668823d008a03046978d57136235e453b8de3082229e492240c180ea1d443a7860524de073c6948d051aba0884722404580f206c41bf808d00ea024401d8cd10ea21d3c3a585bb0b660dec21786370ba203042a380d9153e214c02f800d02da18143018045041105b62d985c109be0dd41bf82331a5e26c46b68d791446147458340c1847a023403a809119a2030469789b11af2011c10a8de30f8e34e479f40c1811a01e40d8803b00ea1d443a785bb0b660dfc1bd86050c06082402283c710a6153406040d9811a01d40488cd10b7616cc2a380c11a5e26c46b68d790cb6378a060c37506fe08cc03c81b119a201d43a8874f0e9a1d042e285bb06f61814024820916ea108c43b86450f86253c4cc8af105322b6457a8af715e6060c232826f09fa0b4c2be8555066e0c3c3f9408d80f218340cb404980ea1d443a7837f06f618143018049041101ee03a87510e9e17142e0860500f6180a03cc075011a2c6403a87510e9e023430186050b8a33442e0837f06f60dd41b68078811b01d4048816c808f011c66840799a2e01e403dc20507b901e603a87510e9e180c1db8605039e33e411089b31a3500ee66280750ea21d2c1bf837b06da01ec01d92eb0036007c03c863d147a0eac958820d25e20b0c0468245192e2044650408d9a3a204469240798076006c975807b06fe17142e0837b00f2083466d83e5109d01e601d801f25d601d43a8874b07c500ee03d803b00ea024403c823d06fe0dec1ba836d178e086c10a87c1241201d43a8874f0c0a073c0db8cbe80f301e403a80910ea21d2c046863d018202dc06c8807199a01d43a8874f02da180c1db839e82db0dfc1bd837506da2f1a06cc37f06ea00ec11b821b19a2000400385bb2432205c10b83f707da0b9c289840925e6058c04a408d8ea21d2c9bd407980f201ee1ba837f007608cc10d8cd100ea008400e93130122355c64b843301b208f453b80478822351201dc00100ea011c01d8021011a01ec0d5408d80ea00ec0108091008e)) (q (ReplayFast.packedGroup 6 0x65c39f86950b7a0dcc3928185030e177441c82ed05e21c543638a19024a291a363c98f0d2a062c0bd81870e8e0b4c27e86c7110a22344489365188e2ddc51d86c9145a04942c58587126a283450982b504c618d435789d8945b062c0c2893f0f12098c522862b145928ee0c581851476049449f878908ca29143148a429477062c0c389350f12119450b862914191c562de83730dba1c940c2818714761c5450d4a3b824a158c524498f830a061c0c4898f024a261a364c74705a613f436486c69073062c0c2817b030e062451a8967174a27d44d28ba30e8a158c16984fd0d8e22344478c470f122e843148b970b16119442146e38b8e0df4370c5fd164d065e0c2818711fa16f41b986dd0e4a065c3708185146a061c09189f4832f06140c386ef0dc6065a370c185030e1b8403ac0751475152616082890582183439a8aab0d664bdc94c82e317822efc38283010b1e29b441c867f0ba60e1c00483890a9207342de824f053129b61718503039600242e9867f14da1b6a5e0c60d0e6a0b045df830115561acc33d8839038e093c14c85bd270d20e616087350d664a6428186db0c1a2efc1808aab10b617dc41c81f50ba618dc14c920f070e0e142e3845c977f0b041464aab85f62aac19482868e130df41b9818703161c225ddc0f701f63efa5dcc56b02c52ed65da8fc3095644625dbc56b06552ed625484ad1f712ebe17c828a9757087c0c84ba99fc203dc85f49fb96fe27ea5cfc01725d12e6e1de92a8972705fc0c1806e970b180439f4b838b3605d25c0c2e30d021b6a13dc27b01e92dfe1d9847507692dd6990839c96e71014239840696d70a7c1454b698132159c2114b6586e20da409f83068b43168439f4b5185461a4a5a2c54109492cd614582d705192ca6308938e8ecb0d140d7876526851a7623983f7094a1a742514b1b8c1e101a58cc301162f0afc1464b15801e48a2588c1f10c0d2c3e0c5818706e6171c2de837d08460264119818b030e004c04a4b0b8e6a18da412c4a9104a3f52584c3b7160f073c3044af78316061400f844d018d2bce3888653096a0a4433a4af1a5060642577c3bf15d7075494e4ae98d961a32573c0090ba52b96388865315c7323c3104ad986361c6a01bc157006e036a567c5d50d961822556c6230c052aae17d8706953f0b7c16b81ca947f12d4066c3cb0d7a0e4c51f85ec811b15942c7808c8197032c00380cc953b0be414c4a8f82822a362b5815895070f5c00d83b094f70a2411cc31d051908d611a8371047129e61bb836f05ae08dc0d34a6b80a60134280848306d91e261378471046113a616984fd02221e2406e44e589d216bc2724a698ae6108a52ac2d904e606f41064a5390fa1a9a527c1cd03960a24146834704e60b7c1508298949b141c27f83b2845f13641da422d845a08bc14c4825904a0e4a51fc7ff10b128f6030844d080528be1da863b0c7a18342e44a278c9e4eb45934a23804221e41da850107c9288600e8c48943f183c2298402942b07bc00880190bae3cac0d6863313fb072c1a682d7006927ee1f283b293a715a439249b38002066c0e449b188f64a9c21649ad8b261c0439f49ab8b3a268e1a8873e92fb0d2c39f49738c6e25c631f896184ee2c9a4a7c3b1076a1d9e2c787669283104c1c841778b3605da48aceef0e35244e92c8394921315c40ac4201802208040d6489d87960e42444c4a5094613fc273487980420ec243bc01103de213a42dc01d04ae0732429c589067a1fca3ddc7bb005d213e0d58325035921160f881ab0002072a410c021076910ae0f781ca884f10ac2dc84269023004491e47dd8d661ae43e1c5030db51ef619080928f771db440047a1877e0e423cfc47901e51e5e34f85ec8f1714fc252477f83f6313a3b3c50104bd1d9616c874a8ec30d3c2cd81788ea30d240bc474f8b3e168431f474d885e0344064474b84f20c7c14c4741896a0e4a397c1f10c111bb61d2845c8dbf062c0c48019002207bc02646c1877a17ac1cf869f9012216234ec4ff0d37165c1b646978e6a1ac2341c6390c7e32f40e4466b8a7e1012334c41107d9191e1a48595027e05d2322d209100a0e8434e81b886570cac0b146438d5a4e0a309c5030db118063068a4a8bc30b9430045c98b320d44357873e8b8b0a0c07a45c183b217b442d81b88b77292c39345b38bae06a22d2c60d0e4915f629f84a28aab16e42db85ad000e000400e802109c20fdc1f5856b09bf15c425143f78ace15b425143eb8136025413d80f2854b183c02e8421080500d601a82a487c700d49a743ab806a4bea1c1c03527210e0601a933684bf00d412f411d806a04721bfc03525890dee01a882086eb00d4965436d806a172214cc035070508762048199885e100a0cbc081149101d609389fa806b00d41c3807502db183c2e9413b8eae065206cc7ff10f10306147875281774c641c94039885e0e7a01ac0350072339a051c58d06861cba050c8ab0e61024656c89c9024a28a2046c49d0a9100e609d8038811728a44a780a3014229da01dc61313a500de9ac8796806b334401b8411007600d42e285bb0072108c36e874d0b660dfc1ba823301162bdc0488221134648c42a3808d1a11024601b808b19a2104401d85c50b7600e421186dd0e9a16cc69992310a8e0234696403780761d3c3a88075006e) (q (ReplayFast.packedGroup 6 0x1c5e3b384068b170a2414582bf05ce3c1c38b858b094e212c3c188990eb627b439147178e6a1c5c789458b8e5e0b14183858b1e251cbe20489168e473d647aa8f5109461c444cf471780ba1c5a162c371063e0c840cbc05d0b9e17340cb8403058a026238bc53f0b7610845944715877a3df2389c0f91dd9162e02e85cd0a82162c5b984a5089e1d8426a83aa8dc70e8c10e83948d930aec144411389ee044a040c18101011b1e1a28a9c814705f405146c58ac21d7203fc00100fd0eae02d83aa8cd717643b2443b8caa10ea322c65119e9190e16c8a78867719ec19d46158ac62b622f0c5d916a117163068b0a85b70b6c08d45bb8c2219aa215c019085516ae2eb88448b43089410a458d8bae1cba2c5c38910a9161e1a78b828a3714245c0451780c22bda1abc3570b4113f636f8a1489f7140c32144f1890a1712274c34b13590b1e2bb82c689a319142f644b98b9620a43ff8809099e0e8c7ea821d264d0f861e5839286c30cb41a1c56f0e490cfe1c285d2854f176415381a886770ca417187230b6e1b6a176c27104b50b3e1328230858b11e407980f1001e003404d826d803609b2089c109022612e4135c82b0f0d08ee42481e9907e19d20cbc05d080905ee39a870c82d708f4065416992a601a44e8416789ba12920a8c4531635053e2e385bd070e108a098c7df05e9012e0c28187028a012c65b412f820a065206fc5d50d96180a06bc5d50d96181205fc51d24b5020616984fd25b901d6306870a809701d409a804a80ef20ac25b4075809606140c38075025626d203ac131009706140c380d7146a012c5d0807506860cfc47e862b164901d60c380d713ea061451a89010b8e0df40258ba1164e01dc040831b0ac606244d280df174613f416981970316259c03a817b017e23f42c68731116a22dc4218b7708ca098c5cb862d164902fe0c58967030a28d40bd862b0c522c945cb82630b1611943f9407786e616f439286010e4d012e0c480d7134a037c5d184fd05a6065c0c389f50316259c0c28a3502f60dcc2de837d04de11c402580810e4a1c9c05f807706260c5c0a7815316822b843ed802717c629d205fc901031226940c58967030a28d40c3834302ce0cfc19d88fd09d22c945b6812f004a009c52a8a7480ef01dc238826f0fe60d8c0a89361021d01de1378076809709bc27e82d30636012c03bc16b02d20d8c03b93611109012e18d856308e209bc27e82d30fe616ac0b38bef017e053402540df832e035c4808189134a061c4fa818b12ce061451a80750b860de40bd83730b7a0d8406f82cf058a0b2c53a8b6d16821b8c1768ba111fa11c42c681e90e4e1b5c2f080810d2a2e2c2b184fb014507a60c489a5030e27d40c28a3502f61974340867b173202042ae84f71229065e06b8901030a28d403a818706e6171c2de837d0e921d0c3a28c2f174223f404086f70b762c9a06fc0d70a2e0d841358189134a061c4fa818b12ce061451a80750b860de40bd83730b7a0df41b187eb0fde01dc9b0819711421ee45c584f114ea009c1f08b9909a21c9c36d80810bba17ec0f48ba1031a11c430a80df15c2019411d44f181ae145c1b0826b00ea13c228bc901030a28d40c38343067623f41768b6c86c3061c06b89f5030a28d41b985bd06260c6c5a08361010113c60c489a5030e27d40c58967030a28d42e1817b06c61fac9b088a1032e2e2c2f084d1173213dc084810e832f4d8403b84fb032d134632e86790102158c38d426b8316259c135826f14ea1b8c5d043cd970a1b5a1b0c67b0e4d0bb62e185b506f20dac35586d9170a4e0a0cbc02908de044c0a680de81af04a406b413383620b0a097c6f71495035e0c28187025e26da03ac5b506d61b740cb873f05da1aac354807501ae0bcc66140d7830a06242de83730dba1c940c5817b030e171c1be8a3512ce2e944fa89a5173a2db43a28563063613c42c382c506761c4466e86cb164e2e8413784710fe501d636e85b506d61cfc34a85bd06e61c940c2817b0a2e148428d81330d8e01d43a280d7024e1c5451984f102231fc441984d081af1d140c2818b02f6061c4da892b13d627cc162833b09e2134441a88310e2e1e3c3f483cd01ae0442099c185030e04ca176c1970b7a0dcc36e8725030a061c1768361026704cc09686e913710d8636e85b506d61cfc34a818b030e22341b086c50e2a049c495847108ca27dc31489f08d8b1b1c27e82d30b7a0dcc36e872500ea1d1428d8517031605ec0c385c706fa1b2442185dd111e2c9c36287130fe620e4093892b04de27da41cc18b030a24ec1378a3686c316f41b986dd0e4a01d436385b506d61cfc34a883906c122360c281871472049c4fc4075830a061c03a48398316061c38a8127067e24ac4ed84710c5627da38ac18b030a24ec2388465146e18a451846c7830a061c0c48983024e262a1b0c35d06c2146c28b817b09fa210c447871485db1b742da836b032e1cfc34a85bd06e61c940c5818502f6171c1be81890d8e2c9c44682ed146a259c5d289a517462e843a2831b05a613f4137883917de1e3c5bb8167110b02fc0a6810e85db062c0c2817b05da0bc44c78125148e292449f8885148922360c5817b030e06244fa8a1b143224d44c38a1705da0bc4442c74505a613f41378b771073224438ac7110d891b1e36e85b506d6) (ReplayFast.packedGroup 6 0x163c26a82c1051a0c74154837706f207e41718a9f0466071c35980010aaa06fc39a832b06da11ec24192d10a9902ee1e580ba930f4bf41f040bb83c602ea47ec1870316024a384c3bd130d18ae31586998d322152315c8fd0c563c5a352c7fd10a22bca195c05d0b9e1734006870900321a7435285b916e6150419546a580ba26d4154836706ee0ae4352828d08420c1c2a089d9894624fc25249b586e20c9c19280f3012524fe27f84c491fb017441d828f0b9a3cdc63f869d1e7608ee388823a9077240441d487b8582071a41dc6991e2d1c8e12781c68d3318ac78342d1858a12e434c82d111fa0b4439184b5051e212492e819504423bd2391c4a70946144c51644af832a1884178c8470f4d0b4625384a30a260a3c2a0853f10f60b44424925d136a0652168c4a70946144c2a0853f10f60a3c2ed883b094e12bc259828f0942128c28985410a7e177416884c70912212442585cb24ba2264404819503260e8c1d0826703a60ee41148221191632243918f211eb20bc438887f30b121bc249dc7110de50b462638c83190a3c7c7a487111092212c2e5925d107e22644048195032619c437983a10452089c16882f1077e079a43dcf371e3a3cec388884b11321bcc1798f2e8d330b1425c86991e623dbc49f8c91051e173402e869d1ee61c4433a8f4d10f61cc611093048d3312e416287310d320a3c30c88548d330b141478f370b9a1a6479c8849107e28b433a85130e1e1c444f68f3a8e6312e4162828f0b761cc441dc84924ba06541108f548e630b14315c28f0c3116ee79b805d109248cc41f83950cea102438885bb1e75162e19089ae89731c4c78942c589720b142c543218eba08842548f54858b0c8448082c50c551a9611986a486430b14480893b094e128425185db05160a2415c883b09f616dc28089d8827b04f419042c59276173402e82c50042253a20fc41f0e6108be224822e94330efc1d0432b80ba107c2018479012a0cac04b42c59202176c25382890942010c3e5883b058a140420485cb0ffe0e441df8885910a00649c548859b3212d46d547b9910a3cda397c345068e32e2190c32102c5162e3dc872f0b1618ac25c491189a6293425042c580ba16ec2e6891105160b1450c47b989721cbc63d87b894330a2c50c8288945b21b47994a1b877e4a8250cc2bd060d285e291925a8d37101c5b9869a942b0d1c0e64a138b5a16bc26249f98b7216fc26249ed8e6a1c12397c4b90b1627b42ed828b05120ae44cf8b33094227dc1a285650b86141c284872e93db20ec281850109aa170c2db85db05160a2415c8b33068a1cbe39789d993b207d4325860a93b30d1414c86c705f62762397c53f0a820c1c39782c48aab00642aa483b933e20ec59949a5874a4e12315c5db0bea008414482b90c5626dc1fb85f9084611cc1d8462b93e627dc144828b068a0ae44d28a830c5526964f989f713da000c14482b902360a2c1a28021074a269431549f7894212942b284c493db173c010800d001e0a241458345057218ae31585bd0b8e27b24f9c4d307aa1fd24f6c4d909a631ec1b6462b80424dfc98a80f305320dd418f80988beb008426e87f5104217d42fc86b10c6a07220dfc1bf0c56182a4f5c3190c1526de1fb89b70845276e324847b0c1527662a685af0b1e45c24dcc40907ee4c6c21181cf136f16fc324847b25f1261e1df8da88b1712e42c587131e0e3dfc77e89871eea488c400926b0eba4b9a4c3cc930f7300842e6805d129d162e783858b1efe261c77e458b89721ee4787805d133e162c78c49b584423d324d6d2fd190d26960fd8052929f112c203894f0805267e1608288931f03ec78e498b877e0e4a4c3c2910c31260e35d867292a715942b68404927f20ac7b446e38b9a1b8a49dcc99096a31da48ac4d30941240678b84a9096a3bf23e5cf6f096a3be2371c3d50be20db42c98636897312e43e586e291fb4da47bc4891877a0e823e5cf17096a3bb221fc05d087e107c20142498f960922447c393263e4eca371c6e31e2d22361df93228dc718641488eec8b17133c37144b98b163cdc25c888510623cc42e6805d08961cbc20144b99e7212e479a8699110b12d4778483b8b1e139a34cc83100ba1a64371469d8a7e16ec34e84068d33131c3c584a51e76144c388884b10a2226433786990de11b8e2e585cd10121ffc37144b98b9a12a4418805d097120e628484a08fb715941b647458d761a5a2c5c7450b161f6c3dc84a7107212d441d48399df220e477e485590563de2422c01b07ae0eca41dcf6f1efe20e626e84a08e8b162c3ed87451e8e3de479b883b10551d162c587db10721d14422883b8f06172c93c875b1012129c2e6828905160aac17381bb047a215425084c70d5e20ec1d148558eba085c7a8484590563d3c110921d0f0518664258783122e214493586750c3206523a2c8451e7a08847a0841124461d143fd8735108e3d243888620908b12d477948399e664da479a47db8fb63de441ac411265120ce247925a8e8b173479e8f410442488c3fd9219102e08543a28668906320ac79947a990a21ea2415c411122d1fbe28e886c8fbf0ef477347db89521ee648b878f88223c423c3c51d24711d961ca931b1002075493592211b3d1d761108f508e93088409d4745885e08f431f473188420db22c5c7130b15)))) (q (q (ReplayFast.packedGroup 6 0x19ae335828a98e70d3413b829898e307c42eb81ad0002189c79543eb812a11e405b83ea98df13fc34d49ed8c1a27b2635c56509fe163c1b64c6588260fba5b9cb7325c6101a631c2d705ba1a3262fc593094920be254882e98ab08ac0ca4c538bb2175c8d14c5180c6428a2aac05b0aa930360098c0c8227157408940a38e86028a5efc38717bd18ce00c863296672ccc867469d8c221a72626c6512361305e2eb8c1695d317545744c098baa30225f1c01d17c528b60318a2c887f183c21f4c4b801e038400b80508c330e1c00f808e8aab186429d855484bf0f5412f46f78baa1bda30cc5550a621862624c3852481311602e894e988700845f18a21187b0a045134c39926e0f82619c42d080130be7dd80111b7130b60eb8d6a9857112c1da4c29885e0ffa4fec5d713f930861028c1b802206b260bc005001227f260ac5131635145e030844d003e145a608c38726192dbe2268b6e945b18445164c0b8442302a607c4ff0d6d30360d681af03da08b2605c41108d93026365868a980b14848ea4c0189060f925e9cbd30cb619648d54bfd97b6196485042f185e20642260c6cb0e2e1a342b784c08a2f0ec428b83b48def1b2c35886f70d1926e614789b897f3217430e46df8c22101a319c6df0c652fbe20484008e2f1b2c34845178a2e113438b8a3c97db144c2004be98d961ac25f3c52307dd0d8634883610d1918ce43b8d5303de18cc0e581ad04e20d3454f829897cb116454149fd9e5607c40d689fd03552f8e22c8257145e216a5f0c6930d160b8c309494f8c1e253a1d7c3b7075d2f7e30885d297b7424c32b909497a7467c32b91a0815b107411580ac979f12d41f04b1d876e2c7234cc9710d3231525e6cb2f0c3d1e6e3cd89b69797088410a4bc9a74a19a2417c4b51fbd1e6e208879c88af1e6c417444588ae11141b6479d8ffe491c3ce4bc7842a08f431d4bc388aa0ed25e0c52f184d2efe1158ba5883a053456c83948d0b1a143834ba38f3e0e52196c32d0e0d2e8632c809c8aab101c2aa8404973b0d3412d4767880e100c1f988790ece20825cbc4171d352e2e141828100a12e0e16e86da97030d240ba4aaf88662abc43a464f8b8a1a64326864e96ef2ddc2eb85d9212d2dde82085d5208520b641684b696db442c2ea910c807300e492b4b51a00a17548014b338bb24292594c225042d2c2e88485d923392bde80685d91f7d2bc677085d91d412b6696d8072955708ac9824aa5a12217548474a9d8b3e05d253cd1c30baa470253ac41d045601ca536d0390bb241ca0f3c26103cd29560eb8baa949308949164a4783ae2bc49bb4a319462212244bc897127528d62558a34948b12ac2549012948709f45934a3b895612a47324a39843e302c5d54a37883a130a51ac4a91fc528ce10681a6946348cc2614a2d8a8a101a4dcc70f095d26de1108c0e833310240cc839e936b15ac04d409381c2024a4d2c1ef144110ee388843a92e317344b9496b877a37d2480c5cd04ae4e4c51048858392073416c820e90ab013c9b7804c815b172c42688490ffe211c92e80ad07210bc6178861e907732c4287839090630efc3a047f78a0a04623dcc11700991e7e4b587fa8f1f0efc716475d877e2aa2398c275053102b6056861e8d33173439a89710b8917e61a981748b170b0442d450f8c2e17aa190c2b90399045e08b811b0a1e0142162c4ff098106fe04980970aea058a0cbc2c5037e162c0108a9f064224442ed873106e20c9c1928197094e128434c84dd0f3e1b5c3ae81cf0bf221e421784a70946144c14787b903261eac92383f11e211d764db8a310131065e0cb83208beb164466c41978e620c94193837306e2176c0108a9f12220a3c2fa89f709b21e7c0cb8f0726fe26e40798098832f107c0cb473180422a7c1544321851e3c1c398875d0f1e0c8420881950f561ffc923839107da1d961db842f10f11d761478f070e621d7402d87648f3f008454181fb189e072c27d89a48ebb176c3988f0700422a7c14787f712020aa41b88327064a0c743cf87f516fe0edc0798b690132051c204875d26111e7e18e828d064a0c9c1b889010fee0a3c4da84fb110a20ec20485f901321e7c43c473180422a7c2e6805d05520dcc4a7458b837e162c16245bba76a3df22c5c28f0bb6162c2dd84a70946144c34c8a2d1062001c42a842f15060ec41db8731109249749198193072207542088da490ab0a3c92888491e9e497491048318b1616ec25384a30a261a64516828f0fee1cc4424925d032a064c0ea82211b3d1cc64368f408d33128426984d909461734294861906e60de4154461980ba107c1b6843d080516ee14787310b160a3c02e85bb0fee1a6422585cd0806102498d81d50c3236aa34cc6191e8d162e480858b0d311cc642a86191061162e1478f070b1628cc783805d051e17343984a3380ba1fde2e78aa48f1f3de42548f748ecb1e3c44247318fee0e543b288010e623cf2518c31901e60f4430549eb84fa0a0c04b49b5864e0c741468761028120ee442883b08120e4c04c83b713d5221641d83948fef10243fb483b900249ac0ca875d978a1d72315c4070806163c2b3854a8aab112420f42d1864a08ca0dfc2c5037e0b42195c2e30db506fe2ed883b0c56129c25084a30b1e131c3e581bf09ce141428085cb1012286444241bf8bb6) (ReplayFast.packedGroup 6 0x1c51c49e58b220ed24d4c82116fe164414849a1843e06524a9cd4f0ff507de2ca859b094907ce0f981f704f5253e2cc84e682f718340bd45f5894217d4252493b80360e14007814f040a4d34481c3d70036014242ad191105645fa3edd0bb01f646223b3c47509021712397c9030ba519ae14682890e5e0c7413d40cd83b20332025c04b0cd51d5e0258c748e63012c3984753809632823a5c04b18e51b8e02589528d8f012c5b9469b80961a6a34ec04b1919171e0258c6a86a7012c1a9425f8096097a2aac04b0aa9170e0258c168b7b012c60645b5809627f2222c04b0ecd10a60258444884b012c34e441f8096107a1f1c04b0dc50e3e0258c448707012c4a7422d809608b21c0c04b0d8d0df60258a6a86f7012c527437980961d2a01ac04b00690dce02583e286db012c1c1436b80960e0208ec04b02390a66025837a8523012c1b6427b80960a620c5c6bf0515062602583b50b222dfc25089110fb5054603081508113022413d404f800e013a0c3c51d07dd0616329893a829f0044537413b80c2287a093c21f0eae2eaa092c7531025022e9338c5a80fb129c91b404b8096102403e837d199e062c0c38099082e315a025c04b199e01f60c48d1a8097062c0c383e706fa012c04c85c70b7a108a025c07d19860f9c1be818b030a061c09d808b029e28a44e48125019608f410a87c7248e0fbc289812700960c1465b412582760f9c1be808b029e061c4e481851452330c217924905ce04944f28cb6829f171c2de8428811704ec1f3837d1986062c0c285c70b7a31ec212808a8277315c1128cc280fb0f9c1be8cc300fa33740c2818706d604ec6868c570286000c1488185030e0f9c1b5813b0096050c0038a5f18f60b9c6728cc308da492410b851d085e10cc3e38cd519961ffc25183b1094e0edc1c78cc682770f9c1b58cc306fa16d40c281870b7a144c1f78813103a1dbc3ad813b028227940018007193631ec62b814f043e337c61a8855198d053e03e814f19b904ee1be8cc305ce04ec10b4291843e053e65d85d9243d04ee0c581870b8e08945b48c5680fb053c62b865d052204ec03e805b1a3504ee1bc8373170d048e173813a80df048c03741898312344a0a7c65d0b8616f4262814e831306140c38d34829f32940a78cc7096a01940c385c70b7a062466784250826281407e89a88523331c4d08291083a315a148c9a119ea34e432e85c3030e16f40c4805d194a131469b829099eb331c2088cce934334e432e85c30b8e16f467a8ca5098a108c69d429199760a444d04cf58cba170c2de84c5029f32940a78cf51a2534ee0c381891696281408389a89a73331c25a8ca49a6f004c03e49e5830a061c69b49a193ca03f44d04d3780be050269ac54100c6050a4d3c107134d05ae217816a9a5b07540c94a5f830a061c6964991835e069c2eb820c9287297c4a180291321349669292849a67205440e920913ab1d6c47ed2b51b424a1203ec18b030e23f403e8094930327144c0810b139900ee01d89d49a6319444264d2f882e08945724d2d80be050a1becca506fa053a694c1f1038d349e62d8d25a4164ad268fc45d0c75347611e92c6961f00b4015891c836b1f0490481b486d716d41b985bd06d634721bec37306fa08dc02d8b0e9a3b0c1c2a6804a948f091452347ada5ce12d43d64d1b829e329268cc1b10045344632d87b09a1f196c3d1408f870e023a0a7c0f7196d01f6688807d161e343c0a785c30b7a344c68c84a325161312686c04b0b8616d40c283730b8e0dac6864d19961e0dcc1b585410a7e0c1c14581a30ba5345e0d182889a27329407c8cd49a1f170c2da818506e6171c1b583f90c22343a49ec957014e24f2688c37306fa08ca687c04b1a1b0eac18348558316062442a4c218bae3082047c017011d34261a583069a0f0a6c1444d058b2e138a1a9c1cb039a0d4c14c4d01854617643484cff877a4c8a67ec413246d0d261a48a9c99f3141408d4239858208e44cf4cf58a82128a677c4a5094613fc2cb84e699db1c84393852b266533a627389f68b4f00040e081a68527169c14947c399ce267c28d82a30f861282673c6d90c2620e20e5c1cb04e60732671c01900420b3266dc1f3049a313a668c021049e07241408a2e999b0c8c662c72113a64de43924cbf8c72115439f4cbd85c20a22282c5050a161282658c6b318fa32b6281832a995709fc07a4a6f8bae29ba650c4ff0ade0db264dc05b00ba1532602cc9b21a630148e74c9b9936476c29190d49937147c28e90dc913f0e1c9954731869a1cc2098c131113d32661a282c298bb08841128c5c890b09d431e40f1890a03c2335c2a30cd5325e0a28c93864e2422360c1d71546185c3604c91849a481a1bac28905160b641ba4bcd979a085251fc1d9147d32362b2859306d9322e12781f5038d32267938f750a463e0a643cc870a43322428f8521237d32268e38523236d321e86890cb0a3a4322642c93f094531be8a6841d1d59254e4a98c6e9907159c1f9854c99030a6c3644c7f854617640d44c7d85821ae2449c28d11260a2a1e4c3c9229e454c2568fca879331f41e48fd098fb12d4255916c98f313942718501076131de0a08a9d869e0a3245bc0c5153a03223f4c3090fd1058e2b881628fd30b243f447cf8f9e22da078c28301e131d600082a30512)) (q (ReplayFast.packedGroup 6 0x2b424afc95f0526283c1f48a1d17fe25e4553429385263ae24afcb4316ce2c8c5ad8211158100de2a982e7060e048401b8ad116a62d9c5af8b6312be27a45ad84eb091615ec0c1831707d2357c39540378132154c01b8a91141625564ba8af917ba217e164818f021a1bd6033885e806f0ce437a87f1006e299c16489de8fe325544eb8b13161a2c14580818308d6043424583e91abe1fc201bc03705260fa4507ca0f17ea2a644bcc10d05922ed2149c2211d3d00de1888bf7143a2ffc553897908be0434164818f014a00dc14946f59d823ae475d865b0a3a1bd2560c3e91d71277e56089df1662063c086885e8b4b3a0c74386d90b6e174c59383710b493a1e1bb8b2681431d0c19b80a10fd13a0e33b856106ee1b52722c5730e49388e37e89d29beb18441ff4def877a1d026f1c1d71a8936e600080030b2216540674dab8d96173406f8609050208226d2c65b1091171e1ff85c70769368614481cb83960a32619c0630a6616c42d68c32953f14cc2d885ad094a165c61941cda76233ac68041cb8396073454f8ca49b2f0ddc93685cd191a0a043044bb780c21092322c65126ea19121bcc3790511025604a8bb7012d363e3078c2b000e4a5466184029b0711d424180c69a7f19447064d05877a34fc44847e5876634141d84455877e0e741f884c70a261f941c9444388aa110a650c433194135e642782368b8b18342e2863f04ee2e720dac245036a4a12698c28b05120b9c1558d249a37194c2e54c8785821ada514c3bd27651f6e02c93248757320411640b38bce4d2c2f4805b0a8613fc50989f9098a0eac1fb8571012a02cc0a146c784f608b40ff81aa8c6b0b0c0f5827a8c630da415e820c86b735fc900865723fd0d563948d07047a0d546bc82e70c6a095c318824f04f6329417c82fb063e204451482c106b606f42e485c30e7e129463f81a9034e20842d685af0006004c3638c871a621f6c5e982190f8e1ffc68d8d7f8cb619649024d1b9a3647e2698c7db0ca2194c32a9202990f1f6c602cc052396196c8e14c058ca619548e34a299a0e35e41278ca505111f6e3ed8a29204603ec8304a2984321f1c3ff8a29190e1f22514c7ff1afe28a46028d309aff35fc8684d319e0649c48044c0581f203dc87347db980a1f6c10c87c9243234c26bfc0fb20dd35f607c8f8a9af703ec83d4d7986aa341c1278b6b96d609ea643cc87145328a451cc0fb01ee3e62514ca29082a0e4c3a08a389a63478469891e29a0f0ae46834d778b7e4aca6bac0011ae713740c44d7189ba27da452c71b114a12da395c46b0e5535be28686d69adb1b2c38b856f0d19170e2eb85c30ba535a602e842486f30d140d781ad05b20de2607c509181d359e28486968a1733e428582db19793596328931c9ac70d941b8825a9ac319442e54d5d883a08943104d5b88660e7a44bc653112d1c062e68403080e1d642b3863709d21cec380854a9ab3128c250852909aa0a426abc41d0f413556139820906ce096a6a8c27304b60d9c1064d4f8ca21af46b14d4d843e0852678c7552509105667883bd082933c667890d69a97286498f87a09a93107448b4d4780a6013424183da9a8b4c0c0c94751894a128428984a72471050e0a18751028d350e31d89950c6d35066a085ca913710cc44d4cf58ffe33d26a0c8090ffe0e8469fc4c704460e4a69ec225261d01f6250851300f934ee2088a309a7310441cd4d37883a08ac8ae421d90121ffc1cf821d072134d61de8d3483331e045188805033134d61e58e209a3717742ed818d15e228dc8ec4c6d8f561c3c9238c6d0e1533763b48805078a33741cf46e38a821b8c252418983121292689d08b09ba41e2686c3bd1562130a67ad247103d1b8e2e6854100c61b8a672c3bd156228da66ec0a5005d1a162e682850d09335625286e38dc6128a667c41715c9332e1458b350069331e14082d904f526262bf874302fe0c344c446e185021b8250fc7350c1a18e2202c6110809262637789888f9f4a4c3e7824a94230c0438683510519266e0038001013526561aa873e905b08940ca87ab0f4e491c90c884718f60fba083c069020e360a134c78904d2287a025c04b276117be2c484611085121614184848ac317bc59341098ac226540848ac88ac30434083899a8aaf20b474182252145154e2ab8553140a154450445538aa6156450845578aba15842ab8bd88a8f05040a280630a8d0d7e2e6868a86b70b04274403786be0d6c01b4cc38ada11ec148408988fe02221e6c6a90a0616641e64a1f88e2287a65dccbb044208ac75b4cbb9d3a089488243cd879a184a65bc4db0949329618e834704f502fe32d80be9943196c28e92509937008451781cc978700849bf89f3052213645e14c8d8b9a49da63dc225176631d6374821698e719643e893b298d706ec905821498af194490d4c458b3218da61ac1d71bfa0ef46ff496b9bde25ac6f64c178b2e166431f4c0d861a0c5c1898ac2976b063c42f4a77844229da5c3c3d105212dce28393348887110c1484a6f89b20a42535c2251ca9297e5da911526e244ca3ccc79902a910162978404949f03ec7d3482f905e45fc2568fd8946b28d48c04a3989523eb217bc157044a0bda514d0df21c61474877482d8456088474347f18af6122c275882d0fe1287e13780dc93fb200493587fb2432) (q (ReplayFast.packedGroup 6 0x2860508f9d20e612ac84840a181423e6425a906e814312b42548f92810f042c16584b704d6043a03cc4cf1f31013e001804e80db0e141c380b908b900de07d8fae805700dc2e78009052a290c159832300560b94140808704f60d1450a402b80560a0c593402b80da144428680370012001402982950a1216dc1598323070e29a42e78a43035e002c04b80a1065e041c03c828900561b3438f402b80120b743a586d50392197401588d7117a231446582cb0052044a015c385030200ac61a8e16805700ac01688b8814300140058097001201442e781af070a0cbc0838079058e0c4c1c5896b0056230203cc005001201442e781af11e6238c46c88bf01b6009c463406d80da16b415983230e4a01b42bc803707120c5c65a838507b60acc1c38a69000a173c14a8a43035e00242e886dd0e6e1bf44b08b2712e607243a7825d06ee0a0c2cb86d900a21a540508079052e241203cc009000a01440e485cf0ba2055c05188e30e5e236447788bf1216241c18882c9030611ac2758078814713cc08680a308ce11bc46041578ab21544487410d870a237c0d988ec81471d0c39680a3116a22ec0c18842814323cc47b88f511f6234c27984670ab2028a036c29100da1c7474386da80db00dc0058a43070e29a400282910aee026c1c48317052a15a465a838507b6055c05088d911ba236c46a82c7119604340368e5a82af002c002809b07120e1c47988f711ea238446788f909e6119c1c5806d0a42319c3d98ec70a321b12050c03707120c5c14885770ad20e141ed838714d2290c05088e711c60bdc47588cd021a3fac7f6851d1fe9028601b800b14860e1c5348005052215dc04d8389062e0a542e781af031e028448688d100da395407c8ea081430a442bb8037071200142e78295148606bc0c7838507b60c5c1338cb50012297c32e8961164e07241bb82830db201441448ec50302138435580a102ae036a18bc6790ade12fa189c2c705ee063c47b838b11e90bde473838b11c90b1e46e838b11b50ace14a828a852f0e1447381b311b9041e004800500a6234448288c9121a23dc46e88c3005a041a14ac2e30cf61b6c2db938685271d0c969420b889e25ca0d9c18f030305a44b583cb077e44820bfc50309cd05a66f6911703b243ca0abc2c902ae265c4908985031e04342ae86f482af0b24013810b12da255c4a6874306820c440c792aa81b7063c6d880db13fe042c4c240db821a269a050c1830302247c48d8921031e342c61d83c503b2340c3fa8cf6810f0b941068ca3041501e63a183410b0a1fca035d0f321f60ef487a406983aa075c7054067905e28d48ce403780ce0dc41bb80370db616dc3934037806e19dc94b4067806e158494b4037806e2c9c1b88720806f0cec2d286950e1e190432e86770cf22c9c37085d306d209741b8827d04ee0a0c72281a9058e274c311816d0c4a026401b874300d2019c55b8ac513922964576834102fe0c4c16492cc80cf1d0c2a9869500f215fc035830702420a24356806713ba28144968a03140e0d040c180a080cf05fc18b80db010e25145448067052d036e3a18b1f169a2d2c4ac8b4906820286275846525a5021e18b817f0e860b240c782950faa4ab40d087eb02aa0d040868b2c80d701ac04340798aa628245a78a8b17b2217c4b7406b80f201aa043cb3d14e22e3c4f7885f12c501e63a183370dde1ccc45788ab25221f8406d89bf01422782035ca8714062d245c682c9066e2622034c0990aa606a434a807900d2021c03583e902d2259459f8b9513e2055c539416987d215fc3a183370dde4a4c45788ab25221f8406d83390142278a06dc30b025a0bda035c29300da01ac4958929124a1bbc0c7912e810f05a4043833706822c92043c7430e6622bc06d929113ea2d045cc8967021a021a0b4c977141a2d6454b8bf302af01ac4bc40db91664d64455845f02ae02844e1894901b629820abc45f13ce257459080db80da029406d40a1831e1fa462e8cfa80d31d0c34a806913a22b845668a5d15fe05fc19b85891b121fa2034c6950afe01a435681690142055a0b4c94b15b62b4c52b8ab5014a0cf40d987ce82af15fc19b86ef252622bc45888370fb2149c1f48ac714b62ae456a82c903660aca034c57f0e8601a419b86ef01424a4c45788370a4e14941f48afd09162bea034cadf12962b0c4e38add09d611ac6068069021a2192050c57f0dde04b44e289bd124e060c05040798132154c0d4869505ce0c1c090899f09460a24356807902d20d742bf8157139a273c4e5848b07d23b5a0abc74302fe055c5598ac715962b241a0845f09d64b4a0abc31302ae0a5c3c88abb11560d04949435d93a22c0c5668313052d05a6375816907d20d72375c9cb00d225421aec35d083a1874431926b0eb60644375821722811bae0eb91b886bb44bc30e86eb191d01e603c806d00d624c4499893512522494497848b031e0fa489340798e860a4c03c835d0f2a279c5ae8b6112ba05fc18b84eb0b0a1caa3cac7430afe0fa44f18b5716aa256c0bf831709d61caa1aec311031e0ce414b8a9b07d22a4a03ccea51d323a8432d851d00f10ce64e183e913810a5e08681570f221e5445587d3052e0d7416492930e66161454a40378132154c14486ad093e1fc401b83388fe32a44505895516a50ce619c895f0fe2) (ReplayFast.packedGroup 6 0x47040a6822512421dc4039492587221fe43fd8773124a2c2c57b8a4921c52496490900b23364384491c4b5044a2e92490c87d10821af45e88c4c923f3b847638e610ca212d448b476788960ec461585010c1e10243b383fe923b176c33c47678a7214bc3b38290923703e451c8f8a923345fc88490bd177e3f7a487d2810b411d9e3b384e2921b03ec812490b89522cdc7ea490783aa05a2482c1d90bd523ee110915c858f0b1c721822b1e5d23e610a88f7844a088474d48f5876211ec47a45c78896183c9bf85c711eb15b421648f387aa0a42279c44b0c1e13cc2c98c2b000e2c6a477c409027523b6122816e91d71f1c3df877510ba01c4473c2690c3d07ae0f581ed04f5239610f926b1825238e1de821c895f088420884af11be0a3c90e886291c315844dc8c0891bf104431046d1854634049d8828b0ac21b4464c437b8baa00841bd931505720af413d829d05160c8c34948dd872a4c2c3fd828f24324d1a0e5c00703951a162e68301051a0a2c1a886850d7d236e267887491b3194432c91c291af19441ad48d583ee2e02469c0fb1af9234613e8638919f006c6b948cd8cae044a3b7c7c30edd232e0eb880e9193088414e828b05ce30c2463c221186122e625a8e5880a700646d082b91172354c0f7801100a6231c14f8731022d231e4088b89051519de0108676821f043c59548c581f23942461c0fb1d11044e424878324ba49e408948c185160a3444982d706ca0aa2197c543065d1b263648ad71849223e254888e917f006418b48bd8e6a3362382c5cd06521c1245dc653109122e62e780111481014e6a981ef00a522d61558d6a9167136425e82909163075c3f4815702cb202c68240af853a1e52029c0070006014c02680af04ea0592457d2230822306234ec5cd1559188e25084a5071217545258be90d9612ec311869d07b2180a455c36506e20bec3068792865333b4194923a914b05ec4f682fb19d90ed62e483b4906f173413d8cd1049e07246638cbe876b26ac1da432f8b9a0c14197805f106d219600f83c690bf128c1458c93028d0cbe18285430e160cbc0a348578dc615fa181c3031d1d210e2e78b9e906f128c252828d05161d8464b482f877e2a023f9c21f10fd1fc600787b280df087c06992c1048a1e943d587790eea01bc05447e9a4f249ac08947e182c215ac9bc47d989420a2434782dd0d5a339a3eac801103d1f4e1c292ce85bf0b7c65247cf80be033a3e1c2d905be0a22375c2d90dd51d3e1b4874e8f7710bc60a41f383e6313a3d9c38726911a8e35e86510d451e6620b8a488f2b48ec14482b904f51e4e146870b05160ca416b827a8f231144148476f840e09ea3aac4bb09aa127a3a7c27f116d1d0e88d85d923911cce2e6863f182e1abc63c469987620ed4280873318f21d9c34c47338b621a62397c18308b2193a396c15d0845009e4a18b0f12ae009c4ce472b8a520a42390c68d0d261424675471f8ca6285a38ed2950e2f1abc31b44d789ae4a52268c3c503b2210426846fd83aa351237ac64b0c091bbe0ff827a8ddb165c37646eb84e606f410446778aca293433b46e183e2132a1bcc37905151b6e36585d501ae1b6630486d589020f72366c3bd14fe1e141d046c983c6064a33fc67f195913062ea84c08d8b194460341b3877e06ca27bc44b1b1d021e27b80868c6b0b6431a4109821226022f7c7430bdd19ee1608cb087d7001c1f544ad863612b2318c3670c6119e6308833e8cef00844d4463385fe31da2fccd070f8516966298b6c80db167c03645898caa35fa2c2c5d51ad915fe1c3816c8af3007464845778b22320a2b7c0110c6515862ea8716830711640c145538646388a2a8c50719850f8e1e883e28a4f1b2c2ea868b06521c5a292c50709ba0f445f4869d0949145632c89ac84c310441109237244614543fd88012432211c9358217042a18840c8819506660984187871b05922eb2136c01704d90b1e11082c68a43395c07b8e848a3311dc31f45118e6a1f72040c747010114362808483052113ce2cb8c448917031c22d848a89d71aa427344e188a628b225fc22114d512b630a85630f31122e223829088df3bb407b8f0488d729f44a380291325119e7cd81d91f1d119620a8de088bf1c2c2c98706806b0d1c01a444f90ae248c48c80a71239112607b9024887b3e641aec0f720550d062ad88a4867b05a470b81d71bf9037e6048beb01bd0cee26e9294867320743ad881324ba492a18bc99f03970b040e543138e6a3422188c58f09ce16dc2a6429d853a0a8413d42f7801e3122156c54326962e9c182860d05590b96308853f07fd0b1e1128e4084d7018400f83828167412c12e8011016609ac827805d001a006c826860f058d0b2e10d814e858f066482985d704ba174a0ccc3bd033109ae135904d04ba006c55082b3a0420a5e07b8f8e84d7097458a8f090f2602ce00980b300964152059cf8f0026197432a865320a24164059826a852b09ec11681fd034d09ae07b902084cf0a74364425d87122fc4828420b94c6105c06988130ede4e720d9c7bb0f41060e00f83b0830316c4307820a82af200493587f92412044e0dc810f977a064a086c83124fe4cfa085c2450eaa316a083c0210391036e2a080630802112421e84a3094a050c27f85710521028e06385f9019101e67ca80791f3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46e16d8cbd0235135e07a8cab09e20ddc96f44679c52034c7ba445788ae0552225c34d06a218f219ac81d0fa901f626e807d02cd0c2e1228c6b256a34943bd830b0f6a0cd492383f10b024aea222c4a10cee12921f1cb7f11e60eca1c7c16709ba19dc250433da4f22752195c7ff1a3500de01b810904bf03e47c84169867a05a448381e322a1060632d901c806f0604195844b0c1e01742018b1b071e006c2228109006e09ac12f84d701f236b47c78fa11dda119c1228d1084bf0604195844b0c1e017458d853b0a26100c084891904be4a5426383e3260113de244865b17f913ce07c8f9e87c7100c204838701f2242c5258f9c854b03e47d041818896183c195805d16360a940848489006e18ac2a5929503020f8c19f43ff8cb641da195c32b260204221c1d04b1b9e0764838432b82121224225860f0656018c1c184451636100c00d85130a76102407c83ff09e63e3c7ce8dad0142242c1ca84c70ff24a54904825f11da3e6a279c10901f2112c19580630c1e111427b865b09e63e3a27bc0371f4113ce195810901f20ffc122844b0c1e018c2018b1b0a6214ec28983830036112c3078387149610b44d8891908fa18dc38e8729051a0b9c3e443ff84d63bb2195c8d30213112c30784f316360ffc003805d076230ac23d8501021215b41c6410989ee41841c3844b09e62c6c30785d307fe001c1d8847b1856018c02e84f7006e042435a85d9085a25cc2d6832a8213112c2798b1b000e0ec4615860f07fe11ec1db805d0cf213dc01b8387021210242168973207e16b42b988fb09c60a3c39986a90d1d042633c84f7089613cc58d805d0c1e0ffc00383b108f60edc615840900c62a0c2168235207e15d447d828f1cf2087c3fb8a3902123eb2279c4f30c1e0e1c9458554922b17fc61e455589e600dc2aa806309ee001c615858f0a9616e4225860f070e174c2eb897106571724195490f883a243a195ca7b065513ce01b855500c619e427b80071856112c1d883b700ba183c48e89150c8218dc27985c90e7a0a3453d8306922b1e7c48a8ebb0fce248248ac91f043e24823cfcea122122454112879e924310743cf491f9dca3b8474687110fce4a243eb47338bb6174a195c3b10a0231e42e9832b0b921ccc31b432b851a0a24189832b0d651cce15d874b0e65247648d84f70aaa00dc03180071856163c2a585b90896183c4b985c905120a34150831309d1246e30783871495245620e8ea08fcf08ac1108eba8aab112c30784030ace13dc1c38915123615543f383e30ba51f9e3078387149613cc325844b088a00dc13592950b1e18ac3f3836506ce0bfc4bf45558896183c20185670706006c22284f704d6155429d84d704be10b494a847d0c7618dc6aa86a913b5246e48a86b58c1e0e1c33345558896183c2018567088a00dc135862b0a964a542c9863f0c6e192c2fd8b9d0d69135e225860f0a76155412f84d68f3f1e7c1c849158896183c20184090706006c222867909ee24520c0c5930301246601b844b0c1e13cc23e84e2922b41446ea908f079622743fc9209108223d60b78c231209230e49b889c89e700dc225860f0c7618dc27989948fcf1cfc37cc25b0c7d19e683784f78cf2112c65986f9000e2c6c299849d09ed19e601b844b0c1e1f9c2d888c307620cec00386790805230e2d880370896183c240863b0c6e128426e89948fcf1f9c251472b8a661caa3f3c5330a52245414846f98896183c1d88c2b09b212742a883fe89c7138c4b9467988fa350a271c9950e7e18ec1b4875882c311f4216403782c2112c01b8007084a28b421e44bf9bca03dc6de417794723eb20b0c44b006e001c2128a2d123504be32c86512019024632a901880771d645218371037d00de2258a2d0c1e0e1c1c783b118560edc01b928b00760584048812f097e138c3e387ff0722107473080fb1ca504be5278fde81230e1c307928b076e28b404884ab025e442475d90bd083a08ac0bb412f8956183c1c3928b0ba619741db8a2d0cf2088427187bf24ba04ba33ccaf12152171e20e822502ef053449240918c1e0e1c94583b7145a0e4c3fd921902ee0244271c5010c1e085c10a82e7047a18ec2408bc1071905de07c867882c30e3c225857d11ea0b92048c0f70aad00ee22583b1070e00dc300860f0ba6193c1c7928b18561404516803b07a60e342979379184e0ffc17384090122416c47b82170eb603e47f986590f05024676390cb1fda45fc112814d0fce085a01dc44b07620e1c01b86010c1e174c327838f251608d46158501145a09ac1f289b10b72120417283ff02c218ec31b84e90df205dc4868ec721963fb48bf8225029a00ec04840378c1e112c1c78c2b006e171c2be83b10a024dfc1c6852f07fe15cc2d689ed09c51dc607c8fa88ecf03e4527467992323aea1c6c291085a163c1ff403788960ec46158501006e15f494d82e4806f112c1d88679123a193c0c68c2b098e0e3c516860f0ece0ec41db891f0ee219641c6892b118603e41c889230ff2248401b48c3918605344948922918743344938b32871b230c51d838d01f21fe473289211cc524ae32c83b1076e03e44918a4f044a2494494cfef124f24843c0492595b20e42491d2ff1fe1247e48f80fb01f23eca48fd19f1dc6471480790e5124647fa3b8c91f124a432c7f6917f2386) (ReplayFast.packedGroup 6 0x884913403f80de014434480fb0cee00fc4468a0f1ea100fe6d38d9f1b5236042be81d7077a087c253803e8cef1a24028806f01f61e34446867720c11e3607d878d0f1615f426384a719fe375a3c6ce2d1b26281c704406f80a21a2407d806f058e366c1df888d15d61074725406f8d12014407d80f70c220e1c3c68a4b00de28223b4c7690061282639b8d931c12087c4a3478d8d1203ec07b878d00df223403747698ed21e94696406f9cc201bc7ef488d8f1615f426384a711191e36344805101f60e5c1c3878d252e282429f878b0afa1c1427f93889413364c7048e311c5e087c504478d870e1802028c68901f601445068a0f0a7e129425180f7098e129c67f8f9a81831e341d182ab100603041444a0f9e2619de8478677148d283602880fb0d121dbc8304a05898e129c67f476f8f1615f426384a719fe418a028c0fb00a21dbc1c3861114961cdc33b899d9e26251e4ce8d268edf0e1c3088a4b20c21cde29f88a480a303ec3448611070e251c789853f0f1610942be8a1109fe000c00384a72672180438282e30e6e22ac3b78050928f1a241cb8387140a14fc3c5857d09fe4ce43008946940b28142ee80fb17be19dc8498aa5141319449134a0581f61a24308838717be292c830853f0e0a1a143c584250afa1cdc45584ff0006001c253876f05c6014602883b70aa22aa421782e480a30144078860a8d1303ec3444083889a28f402e801f0b5e020a3dfc245179514ee0eb853a8107312404180a28d131a2401b907a8d130e1c3088689149600dc2be84a71ad22edc65d87bf1c8e3d347ad841d11b91efe82e8d69197614fc3088213848a0ca438582e704261f043df920924ba49ec95a4689806e281434489a923111a260eb8bdf176e15f46b488330d12282c7b8918d11f63b4a344c1d70ca228247238f4d1ede049c3449340941328240eb853b1d6d282e29f857d0c220e1c4f683df0651282682e8a07843e291a502c03701ee3fea4facde513ea3c9a501cfb10ca63ed23d1c7a3267d2806209935718c90ebe21783af1dcd27fe10f841311b927d658a8e8c93e33a443288e9293df436c32890d893d3430c32890c085c71b5c9c182e30511279e1558c0293c7189419f49e189ce140c34549dfa06240b4362902e93bb00741269310922b00840c18be3122a2882459c75b06691e6e496893b088633421bdc0210f350dce010937f13e61114459837a83eb22ac13d40af93e61754952844506e624b426c8879052211dc30381f5015d1f1614883d1076519d610b87c50309036691180d90ce919f633e84a093b70e7c5548807094e205c9c049d78b6e16bc2a6875493ab088445a49d38ca6255a479c8f30941274669983f092b70aac4ad49cfa65a21d24e6c65b0caa43ba4e5d0330ca640ba4bcc8d312f1271e28e83988f0f12a43c343998b961ffc4148a8124a20e647ea4979a04a40ac80f89792051271686e865321b1270e873865321c51cbe397939a9383088447049bf89521954415467d8cfa1a5a4dec513247126e6110824513722f2a470c41111c2129c457930b0e1e0a3c57449b9a4ca4b024cac5cb248e26541f749b18cae255a4d5c1d9101d25be155896e935308844d3cc2d133b0aac09148b5916a048a4cbc3c51a9d26561108c7515c50e2e26780c3105231cc24d838b017d264e1a2830706de0b0a3cec4130f392626251831109412616208840c9267003c49949819e0a39ac58a8dc692f3251481146e990da1ba45714977844212bc43686e98dd24c3a4bad21917ad25be1478de292db196498e496b88264d9a419c1d7022509862088261092220ca4a2c41104420ce446e8b7d07dd0ece00f89450765259e0eb83bd1401259620884c383ae055c261496399ea3582091c289051a0a3c09149618512257e146828f05ce1d224aec1d5101d256e14786fc92774a94057469f853a0a2a17ec4cf078a309434f82fc920700441028a8312764e6448180b101e125661df888e92af07543c08849241249744aac1b9177a34b245ec1f10546012c3ab8c7f0516004c5c48f2a8d734bf44184593894a128435c8593117925461448c9905152536008804a929734a401a85aa9293201490483a1161206e24a3c94f0e091bfe35986ff1a1124de1d6827a87c330e4532416f87c224dc0b74945920e0ec24a1ca1319b118c615185d927621c84318863506460a2a337c8510cdd24d62ea833e92670e145284931899e1b12497c4bb0fa924b629593789257006c148844307a60ec2494c3bd1a7101f6208807c924f10bc47a49238aae489a479c7350d2e1424479491fa15e1944856491d84f607d4161449d893a0b1248cc3c507963b0a485c3570c6d05ce0b980c6920f134c214467f882e08940c887ab18621dd49238a248bef17dc33f48fb843e042a08cc505023123ce3588b830d711fde5e5926518c11f9e5b7844d00c2127420047d59ab214cc25147c9869a18f23c8c05d01290d0e1918342888311043c8477b80020ec206dc0630a82036c20047338522140c41c471d84fe11fc041803d01e91aa60658283869205d201dc759050600ea1edc47b07b519e61158e5e8cef08943f38ea08c570f442c0c0610e560a441fb84008adb004c3d940db889a036a286c061003e028c28683b08aab4224388908c8a770884085453185c649b2280c5131851)) (q (ReplayFast.packedGroup 6 0x27fe07c8dac926b1e049288805092a0e8a24cc491093248da462c9350a7a04cc50488c5026614f497b82ab174e0a3c6a281cf13fe39e2462c1330a7a24d450481330a7a4bdc1558ba7051e35140e789ff1189282602f8a0920de0c142098a1520c128767f482f71cb5285610f85c50fd2144c3ba93a7028d28269808ba7051e03e42098f91043e1714247930a93ff038400792f7174e0b5c4c0c0170f7124d601f9085007e236e07c8f968a7b14f446d803f12f204cc836893520b608846e788b583aa22d249ac3890bba027c0128b1520b60ce41108e73026b105c47583ef026a085a3f4c7c70f561fca331c12900e514f601f8979126a236c09980f70a7a25143f48db48a7b25141c4853d0c02419419a8cf504564da4935886111be198c0ca49559c0e088e4aa88090ffe088c50c495583aa255249ac03f08a225e2097c12f201d236e01f8a3912f11fae73a89ff16fa17120a9c15306811f4e3258a1e8f7f133c83a472784a209ea073c0e7009917166328813103a49743ad87f28b77373429ecb151ce1145607d8978895f2efc75c432d951e0522185c633058504ce099803f0e4e25e45d392f7055a0a3c155830b1bc616ea185c03f0e4e25e45d3828f0f7e00fc3938979174e0a3c97b82ab1bc6418a130c7bf2325091e3068735065a0b92099c981007e1c9c4bc81b1174e0c14156828f0266183412382611ea23d7c1108411095e31b40ca42618dba0c2c4b68f65193e32744df826086173d2c7ab85151de9091e306830525ee2e9c39a817b0b8a1afc29e8601126a2fa46bb87d2826700fc393897925ee0aac5d3828f055a177436e813308660c2c660825f1a5645fc20892a31a72351420683b903a6074440a881324124974919885d03760654911824704521fac94788a10c3619842ad871a8fa3236c32c87d0861710cc18541338e4e00fc4bc8ba7051e1efc306803f0e4e25e41828ba714121afc39c8735174e4bdc16b8132941324d482e49f581f23f92156c543055a27b6182832900e9260601f8f11007e1c9c4bc92f70556417c495c92b2569253e07c8fdc8f7f49a43df492ba4161efa111c4c70446262a3f4c1d50fd20cd2491cf0d128a3c2a48fc0f71dd91eb678a8f190d8a3c5a19dc44306751dc607b8dac8e4f28e401f845101ee3e4c4a28f908e0f13746b88d67094114be297905a8e0b03dc7ca45198c1a1cd428c8a1e8b3b03dc7c945918822329c26387508a8b00fc22844e1803624440c484d91255114607b8f9685cb1cd4306817b04d71c1c2b48726842719548f9402b855606ec11e8a1f0c7e11dc015845d0b2227b2087c1d7021d042607581be8183176c9cd4083895612a4802403f810635a40418bb70182020c01f842500c63c748528083084a018c01f8109214e14fc25184a7094a131c67f803f0106109403190ab18a214fc1c38601114a247c49140c1842600fc060936d010614fc01f84a50946131c2538cff1f8103060418213072e0e1c30093390a7e129425184ff0181084e084803f2075030638288a5129d020e060803f0106114427090a8818300fc04184510a8a42a201fc0c109c203045db803f0106432c01f80830182018404f8387217a084c13590d5141227d2109c387043e09ac86a8fad027610243d690e30c02130c87040c1818235a401f80830425042604181088427151410982210b39084e2a290bc81831514041803f018226048658f231d12087c503853f0c220e1c10990cc8183151401f808313021dc450a8f05044214fc25184a7094a131c12280c1085e0b94204930b072a0a3c3fc828924120aac95a4a159d1a087c2ce4771942a1dc40848f248ee31dc40848e8a8ee3281c10f87710212435a50ac10921a9260601f90228ee314fc308838704271804109459d928e3c9a041c083080b13842a24083942a3e8c2ce8a15143a020c3b8809f00ba01941c38a091301020e2ce8a1d080a28543088083204d287650e86771789167651684e10b3928b62a2859d8b3a28547d14a25867a1e0a2cec59d09c2234a4adcba712b64bda2cec5450b3a2854735459d8a8a167410f89471789167650e8545945a018c2a28611060a28942ce870c944b4bdc1828cf3029128768118a1589121142482c3c51209283e2748638933b00dc74e48f9806e4412344c3bf043914e6112922688a300fc5dd44078f6a1f1c47e403f807e0174212803f11f203ec344906f070e2c5402e8a091ba9101602e8611080a100c2038539083d101602e84510882107c202410f8f561ed408748f981f600fc6b49061044226723a2c7450bd9238e5258f168a5f1efc786410d83aa043201fc03f0a5e03ec07b8bb71cc114be01f8689176e03ec297906f00c2184483080f72016295447187aa8a5f2edc47c852f1c2a45fc0ea8a0d843e22d2297c8f90bba2edc030809f0c222824704821f0276114c0a884090a5e10b432488eb178d282630881d5077e08744aac7ab0f6a255247cc017004a17745db8061013e03dc7ef813b08a6054410f84090a5e10b407488eb042a1e3611e80c8807f00fc3c68f0b11f203dc71e48f9843e269c07b8efe8f1b01bc33bc221128d01be07b8f90807f00fc78680fb00de00fc30883871ce619dc525873720dd19de12285dd0c220e1c10f92970c0219dc29f82128cef29e48e2921711f101be01f905a80a3) (q (ReplayFast.packedGroup 6 0x17d45164a35946a4272527c783067a40da523c33d00f528d684c90a103ae194c0894a278ca640720dec1bd13bf19445234937926e46a432891aa926f195c32991a68b5f01f478643e38b6e16bc26983e2923b1c4446f483781ee3e32347c0f71f4106f68508653213902be51a844509a600846d080af037a1e6c1dac38f0042368422284d319d60ae415e83b5106e0dc41508a2705160c8c390868f0b9a12f448e4837871e0084662827b106e1a2c66884bd088506f651a80211b420ae415e80af070a06f494b85db0dc3484c49b41bd946a00846d0838f0556111426380af037a294483841bd946a00846d0838f149e0aac22284c7015e06f420889df0dc20abe07b8f9e837b28d40108da1071e293c0de82bd0572484c13d829f05160b9c0578a27076a426c84c8ba90cae484410c8217047a08943418c9b0b9a10bc2de82af179106f651a80211b420aac22284c7071e06f420886e120ce0dec8224a598cae3e1a52bc27b049e07ca527ca35004236841c782ab088a131c51e81bd149e294683a86c520e5293e51a8021071e368451e81bd0556111426384110dc22926822894520cd1b8636286e1148f195c84f4a418cae406a51ec2b9057a484c1c08b6a946b28d415682b2946b412c03e8a35209528e62508cb313ed28d69b490590cae415a516c4a1163a4a5250ec94521fd0ebe1d792509423451c32b914893e727cc8ba865722ed27ce329865122f127b6880865721fd2796147837893c7455c32b9154939b190c161476588261b864249233241a1d941c840af815e07e4370904a934f2f542a189ec8dc302bc0fc800d08220cd43bb87511e12372c7c780f7204225bc82a9049096a4e5c91c8e6f0a26151464241f98bae0e140f889f300421b840e485b51aea22f468385d303f21814638829f0e9525be3ab86d1097a12ec0c4937f14dd0f561c286671aea13740258d710d9e0f5434e86b092cb004c025490388262f9a006c38500360044481800c815f17740de8965071e269c4b79045015e410c4e1cd65206d269e83a80af20e6359482d496f87ce0dec156806f12f1259681a8373209124762218636871719641c547ef8cb61fba318c1f10c61137e2d684de905b0b6448e479394221e4a3a7c2730e9d1b4e20b882c8ad316b42b441f983f21b4a4adc9cd138513ae28184ea8f2b4a943ca48e58b1e27921f5c00107d513de27b8bda893b159424e48d78d2a235a3e2c38900191bb623a86ec8be7175c58842df84e60b7a036c47900d904f62b5813c821f063408745078d32062424fc4d30f890f461e883d5093d132e1158cce837b06f483181bd11ca412223bc0211b4227cc1c785f3088906f60de847720690ce619c83f088ef06f41b9c94520950c9e25084a5252a141c29b852d170d06f61f3832712f211dc7e0844500423684823838f076a06f421782b1047a0dcc26541bd804236841c783b5088a134c1b982e3037911de47284768ea727e425145698ad21d4c25148e580420e3c2ffcda1076a111426985f386e60b8c0de83a5099618b49c644cb874a041c26585f313c5132e6468638837b00841d881bd0be217fc19f8627039106f60108a2f0c6e06f42e68604864f0c9c82080211b420af415c84450ec21364269937f099522d63289138864f0c9c23bc37b20e10c9e0108da1057211143b084d909a60c9c1d883d1052214b42518571028a4c541c043278042368415e82b9088a1d8426c84d3071e0e942658477064e4e0c2ea8607123a0a845d744cb85224c54296838104f6057c0a24327885e11dc30581cf123a0be45d7828f064e064c0a287ab0a262afa0fcc6d7270607e4265449f852214b424f857102851a66296937889bf14b426f81428cff23943c1454580b616b40ae852d028514f6209889c826b195489b41339cc62c546df410f821e151429e8133007e0ab44bc813501ee22c47c941358712421c83181351cf62c543978dd6826b418c04f821f0fd222d49238134821f1514087853d007e4214847896520dd15162a286990a7a04cc156867f003e256c4b789a7143a28b40c18b7108b22dcc26c8e73180201640514a2d85ee39ca50ec1330a7a0ab44a2895a942b2dcc60084d90145269e099853d055a269c4ad496f928a41c24adc01f20c6060c5b8845903ae0edc5b984d920b6256c738805905ee3004051495b882608ac94e467f807e0ab44bc8133071214f483e905d03ae19fc50a872f844222d234cc1330e5e007c29e84590d324e6a397c10f20f51516087803f0a8a25e415690848b8b3b6458a8e2a891b3af458a8e0a821f043c2e2803f0919171629e8133007e39ec07d8979174e4bdc1828b3512b60a3c1558dd71a8a005c00780e1039e1ee2087c03f021e123607d8979174e25bc97b410f821e14f483885c520c5043e397803f143a075c82f906d077a043c40487ff07420e4c2468b78943b14f401f9086942b39d458a8dd0934f087c4d347f3909a212490c925d0fe525b64b690808e5f03e439748c58a3e25e2397c8c5142a14f4099872f20d52856462853d02663f647f98fef0cb2075c4ab8abd143a36da462c8c51f2228542e281331f2a36b417b8e508b8b104c3f485c50ffe4c9a50ac03f12b61452462c03f1f2d14f646282ad0a791f1626c87c494131f6c13d48c59412231429e895b1ba92826462853d12b6) (ReplayFast.packedGroup 6 0x7d482540af814602bc0fa8945209d08be73d86c51cf9048e03d801f142902be03d801f20e2412c222879b1b42131c1558a50815b01ec00f822f089a11141fa8a230b721432051c07b18864122021c07b17ca010a027c10f2071010e021802500f6027c0278123015e02b4051836b0cae411a1b5c225083a352442685cb094e1dcc90c88470ffe12849ce82170c3e0e4426382e704d20a342ef89e6814701ec00f821f083a251444a88dd0cae129c25084a309a613648468061089a1504051872a815b0e5c056910f0cae25ac47c9106815b02b432b9068815b08ac20e80ad12d62b8c8d291930e22036c8d140af83620ecc08782ad12f240dc1128993083a06c419a8777245a02ba091c04f0086048c82d9039025b087c83b86571129048e1d9810f2206444c6b29119125a1382027c04300f60bdc012801f070a0e5c739804f024604b47528657133a30dc74f412d80f6251409686570ca23b7406d8eea825b0e145bc81d7006e1712091c48d1d823a640eb88cc809f043c736404380f62f9409681f5006e01ec17b801f22823ab487b914d22c631bc11288dd094e02b425084a30cae134c8b4934b0a56048c1b58587120e03a41e98043009e031a096c07b05ee0f9c0fa812d08ee0f54209833508861ddc3ad8073029613749168979055a18cc44982e7042e28444b544dd9f9225147db447787ce44f48798ea9082e11dc4bc82ad13c6455c3c1875b132904b61f381f500f60bdc02f897903060edc23b83d508260e443fd87732432110c926922d124a04b410b8fc888ef44f48798ea91f961e643ba87e88887089411590f087ab3a9c4a28e96876b230c53241f9885a028e07480a281b7036c0fc43b180f6007c1f1844d16de0ec426c862a876701ec030844d0a7e1b7a06dc69900f6150406d84e107664a7c251438f83fa49ca0fcc07b00c2113428b8b6f0b9a13642868529097a10042b98be083eb310c03d40bb80f6007c283407b806e01ec78880bb00f607d42eb81f9071e0ed41ea896f20be422c19d8a24876b02ec0fa81f90aa10e3e05d81f5064f175c99c41f5864e0e5c03d8d1303ea0e3c836908720be09146b984a10036129c0b78dd2871f0c9c03d908a864f07d40d880bb00f61a54193896f071d0e9e2289028871f0cec3c1833d20bd0cee32b8a48864f01ec05d81f50d2a06c499c8bfb0d0a224c1738a412112091462b42618cae42320fac07b209e07d403d838f211507d605d807b0d2a09840fa914d22c645a44b78fcf0cae459425a884b0d7a1c4433741f580f6008422281f51b41098603d80bb27361a148278021036b341c37040bb806e02ea0b3c2af206103062a0806319a902ee03d903d00f63c4403d80c1076a11dc05d82610aa22114445908b09ba35cc0b388cf09420c9c296833b074e110c607850905560aec35886290c16073c10481b506e20b9c4bf488ba32e46647ee84dd02ce233c2508e07067607548ca933f0f531ea4579484592f20e5c82f82451a26423451693070091154603d904e84c346f48a684dd108a45f44dc8e128177244482780bb0a7647bc6b9801b1c560754130888b118d02ee8cb919309ba35cc250801b094e381c2a88bbd017524468a691b90a7645f223bc3b500f60304827908d20be195c02843b580f6008418b908b00f603040108da1088a172423b81f5876a0aac26390870d8a4222060c9930042368495282b901822f0c98a852b03e90306060879b804224443cd8da0949319448fa4a41806e417a2a8d17d1c0e0f848c943f58dc6036c2a08445067e128c26c83f50aa221e251ccd6f0c09264e81e810f209d1f2614688930b921f220a2c14505191d86029856e828b1d840a249639326250e1448a7b05520d9c18345af85e6225a158c4a512861282057cf8d021e3e3a03ec42f056101ee03e85af00fa01ec78c80af17f63c5c4b18f0c815f02bc03e807b036225bc78d8eed1e2e346c3ff93a11e19270e0e7880e8c5f4ec415185d905160d14161836f0a5f3314631452594923e243298f8480fb01ec03e852f070a183433385248acb01bc811452f80fa01ec05781b126722fec156868511260b9c2b2852f20e915962b28245243619447ce80f7205d159682d896320c901f6057807b0aca13746ba81670096144c03e8a39085e0fc492389d10cf901f603e856487ab0f546ba804b09ba12841c285d306f228e428d862f0d61159603d80af036215944b7c96f27620a8c2ec8721199a0a2a2b2c0af0aca270a224c4491f25270e83a905b148e41da491d1c90ca64732383c651235119f68c08d1b23091596057936913be14be297906687a31944520407b815e01ec0878f0700f64ce4057810f07a214942b29045138629b22b2c10f14b5149699c84dd0cfa23ca1e8c07b267202bc2ee83d1070a1834525870687a3043c82289c316ed01ee03d83d11ae6248c21a43d180f60f4403e903887a30f44057892320b614ec83843d180f6059c26e84a107a20cee2b2852509760cea491c07d00f50f461f3807b09ba059c25085650a2635cc00380af142613142a683d10d9e303c65986b1055610bc31483f10c1620540e79209037101ee03d89231e0d29263288a5880f701ec524907480f702bc03d903914b714bc81b407b815e01ec83490770a5f0cf419a407b8cae01ec2e5875b0ffe491c40f852e945b)))) (q (q (ReplayFast.packedGroup 6 0x2382056c41d048a08944878bcd0bc6042a03dc413265101a644b8b328093087c10b4043848a0122006c07b003e35cc02183b1001a422c0218069273e01ec00f800d03120e149d1849f07c6175c19f80ad06d641d48338f9f214239fc84e8653082612d49088cfd072a1fec05dc84718f5028e1738b2880d3010c1d880a28087010c006807b003e0e1405d93a301ce41d406d8bb700d1036e8458167024639fc20990991bb6427406d90a080d30d5c034832881cf01ec00f838501764e8c021800d00221d84432861901ce41d48458e7f08264274850871f206102ee021800d017641140878a34824f289c80c40db8656227205dc00d03ea415a021c043001a02ec15193b105160aac1a281f505860b7482b8d01094e41d484c83e11bb502ee06d80a3801a41d48339045128a422a021c94d00861a64270404380f60bdc06d800d12f207d40219045021e003483390991cfe42840eb82f3024d010e8a39155143a459a006c32f0362028c03d801f070a010c9d1800d07c6175c0c485d3093e0dac17180bb00be269c296815f0946217c25382ff045e0edc4ef8ee6845f365c30487c304f502ee0d8807b003e062424f836b070a0ec49d1939f074e277c4268849102e48cc05d8a0101ee39aa05dcfa11f16240c728400d801a028c03d801f070a010c9d180bb02460d5c11783a5067621249198dd3210e3e5c5e79088874b08bc05d800d008601ec1c2801f2746048c05189df109248cc4b58d85275e39ea117c0bb008601ec1c2801f2746048c19781b112dd02ee006832f0362028c03d801f070a010c9d183c701760ca42638069074e06c41e383a4817700340518043065e06c41e383b30176374c8438f97147e422205dc043065e06c41e380a300f6007c1c293a300f6007c05d84c7094a128428984a7075e33f43288e7c817708bc1ea80f7017640ba1eac0bb1f390f1e5fd862e801b0cbc0d880a300f6007c1c280432746003400880e710ca012c30c8329098e0e9c1d2c07b003e0e149d189df12d608be73d8e511cfa08bc25a8bbd0c890cbe051807b003e0e1402193a3065e0f8c1d885d7001a06242e9849f0b7202b41b584d7209e0e9402f89a70a5a27cc251885f094e0b9c7379049082648444898219085e1e321d2c07b003e0e142eb83e30ba602b41594383896a33f21b5c4bd0da10cbe03d804306d60cbc1c18357209d0e0e021807b003e0dac19783852746048c051838313e625ac737438380f6007c1c2804327460dac091832f12dd01a603d8061089a1864034877a86d707d415940bb8ca225aa051c043014601ec00f838527460ec48368449134e02ec83b905b1ce634bc8394357968a1364269807b089a036c2c085410ea50ca603d84a509420ac429487e713f210b2051c0a3036201ec021832906ae41c41c1818312de0edc6a7907286af01ec00f838500864e8c0918448865301ec021801110ca1122073c07b0022007c1c293a3075a012c0c484e109a614ac194811b00ea0c044e68289053609ec0fe80e6814701ec00f804301460f8c2eb833f209602b62eb8d0703e23cac2bc88bd0dae1814129827b053e31c2051c04300f6028c1ab904b015a41b21abc01f070a4e8c3b080110c324532051c07b0086028c825832f803e341c6d0857907020af45b54123865e4e6a051d0250086028c03d801f070a4e8c83b905b1ce6031e29182f30b51028e03d904b075a341c952857904f501a61d28122808701ec00f8385014606c402183b10312127c22283d500d211640c183b7018e02ec29684a3094e3b9c1b5835e80d30f54222804300f6007c0c4849f014606c41c2845903060edc06380bb0a5a128c25383571dcd010e05181b1008601ec00f8459030600dc5b883b716e60f94241848109b216e4034844507aa1f241fa847b09060f1a222c0430146013c81c816f9b9e26c483b406980f62dc4021818316e60f94240847b090600dc22c80a30362007c82d9037021e1f24034816f078f017c1e382f91b06032400a813704a208cc04c4069821e01a44668e108887195c8e543d58146043c1d9836d855a20dc4bc436b928a0cea0b7cb7307ca16e426c848300f6153446a84a30196129c11e816f20c50d7e32b88b486af195c38340a380f6007c1c280a30312127c1ab836d07aa11640c183b7018e02ec29688c109460b9c253904b07261fec90c8217044240d2063c5b90ad2031c5259379097a0dac1af85fb0f9213a418382590c790f56824836d81460d5c03d801f0bfd057e02f852d05f2057c0a3436b8baa12f4150869286af01ec00f8189093e16e42b483850a560db403a88ab094e0b9c18083572096412422c8183252e18341db85f107aa18ea1abc01f1b420ae4416827b049a041a051c0a303ea40d2051c0370145031e4b188c0815f08843eb40a38146010c03d801f015e0dac0fa80c713e60d5c02f845903062dc41db8b7307ca12046c187c9027e128c2538ee686af110c03d40c7815e07d4021807b003e0acc02f83c70d32005406384d309b2241c14880e50306122c064848106920d5c12887c90c6e0a7417c85cd051210a66628720818f01ec00f84a50942239425d82910852039406383490c8e224a221c45903062dc41db8b7307ca120c24084d90b721f241fac54d05ce235425180cb094e0f5611e895307250f4e1c0869e86d7) (ReplayFast.packedGroup 6 0x9068f482c10f1a4642108c4330e0e1b1400c8e3083c7077c0ed81970f86078c84284330d2a13dc95141e383be1a540ed81970f8641848428211254a24ec1b8837714ae1c1c6ea41df83b641ec0cb81db210a1f0c0ed837b20c1076e38981e30f86077c12081db117e1c1c6e641db83b6419a120c2410f26076c0cb908a8483065c4a741df83be078e3c981db09e5077e0ed9067062e008482e41db83be1f440ed41df87b2097c3e1837b03b7236c0cbc1971e26065c12081db0f26424a0edc241032e1a5417581db0032138427b867f1cf1076e0cb824105d61a54307838703be177427b8a4b19a642546ea81db2121077e0cb824103c6077a175c4050879077e01b819720f5076e110868516f20ec457282eb05de077c0ed84688483065c83041998ca642420cbc3870f86183c3e487e703323c2c12084950cba195478c82c1117e0a242bf8d9b051e065c1df8d371c7d125678d865b1e32238c45f8f150d4e366a120c659099e3c6c06188091432366c27087f31c7d06663f387c90f86097c28080fb108a018c0cc84a90caa1fdc07c87f11b5a0efc41787fb10021ff490c8847251a49ac42887bb092a090426382c10512321c1478982848312a432a87df19c208840c28bcb0e2206440ca82eb05de090430e8507059211a6234928e8f7712a441287bb16e921163c990308fef1e4c850419981f60a9432d80f90332001c031831720610666307838703321fda41dc2ff04f51fde7ce8a4b1f351fc645f8f9e8a03183c26786590fe212a46b08917101220a42048caf0a023f523f8c659099e183c6398b9b01f20efc1c387f10032138433f8e508fe3375c5258dd88fcf03e401b8f948f93101446947c3a60241ba3dfc9191d911a4e32d86928f5347a432891e68f3f0b9c342479b9c66194c717479385821e320f1cdd503c6423a3c6c95f133d1e166e981e3210d1d8632d865523511d4e21989348b2b16540bc472b81f239a238fc3bd13b5059640081648d1721244268a312466205c40f841d1c911a0e91c86650d05149e365868b0a4e3312364c6c91ea51a9635288308e3b1c447ac467585e619d2383c433077e307a331c7750cc5078e0f18c610fee33743d246e19c5e0efc8e146cd8456107403846a783c60f2c2e5878310921ffc935883d10751a0e55583348cdf0184337449b894a126c251466f8a821a643aa8cb70882107c20044e58712292a03fc38100fd126e26384a726450fa697e889c8427196410942f181c606fa03cc91500f2418403c866f0ae628840e78257003a183481f908505e241ba108c21121250b4632888a2842342446b2908480f301e482e8079003a0c5c2b9896d20f101e612f866f07d21a9c00e831709ca15cc3068a2110b6095c34180790bb6174c10887bf213a26fc845421191e2084413c822111d108463ca82d1050a23a410888fe80f319bc3418a21039e15cc306885b04ae007418b92a513ba20b43ca82fb051e1e4c28981930f5620a403c865523e60bc48e44079893603e403c449b8142126a341c85b0556183412b801d0cb2133c36686830e523b2a366ca21039e216c155860d003a0c5c95289dd105a1e5417d828f0d7e064c3948a530f491a9e51081cf10b60aac2b9860d04ae007418b893b13ba0a04341863b0e5210bc35386cd04420642353c659099e1a9c44388828dbf0ef444746d78caa03ec87646cd8f56491c845866920e9141e110862087d319bc2b98549003a141a09ac65902690bc611086c508222dec17843999ac20e643ff893507d24c9a362c669248e26da358c0f721c51a4e32c91cc8d0b0884987466f8cde097c830466f803a0c5c1d28a21039e13dc5bc462f81c2003c3dc462b81c2003c02646299af643522ffc7a925cd17ee7ca80f920f517c671986571c610d6e46b835b0ca6480a0c0c6590301177e51c86068b8b3b8c32b8ee48b2f2ebc13d45739822018422982570ae604ea1ecc0f91f290b6e2df83d901d20b6c02a4581877a0efc7154573803a032438e81c88aa3058c2514517a75e10443fd881707dd1436006903a8a0f40f48228ba1206d138600c87f089bb441c1128e9e89b3194c6fb44d78ca644aa269c5090d61127e3298476891b1dfc8204189877e0622241c4a91a91120619e89d11016273a22ac80b103a200422a4477877e3502222c41314610fd61ca83a3081210bc20043e58a82128c25284ff09ce165c61943e38cae35221c5c51d07150f5614e82888507000c0008db90506033a1e3c4db05210ece00e92e8876322ec3888bf8875f2c546fc43a78caa196c89c43a59f1a03e481f436b800e10921abc94305190bf60ec82fc867f128c50284a481cf40ec073903c865707d48934329878a0caa073c3291762039a194c0e7067e410419485cb0c1e40e41de821d00c601844c7433f949e0ca601f865b01f23f1a085c60f00ba10fc66a892f0e55039e08591310c1e0304073410b821640d2091c3bd0245042e194810a865f172c40487ff0d99048e0918b9a8657249c1cf43298c1e030488a83bd0c1e0304031838722120ca41958f35162a114c750879f1846243a195c21d080d0ca61de860f1be608743da8859080e23d42298f3485bb03ec81441f581f23ef202bc3c500ad062610e85ca82cf03e4617415f89563b9a091c7851dcd042e41b901e81cf3f0485540db8456)) (q (ReplayFast.packedGroup 6 0x1b12364cf670ca63d8a28dc89b0a351b168c28653230105ae3c1878124f220140dd816b07451ade1b8831f14651a5e3078696809b06ac427811f00991a9e82f889b1e151a5e1c485d286531e0441e9279100a0ca21f7c4110f421fe43fd8805102e286499683ee8d0b183c573467f8a820542327c3890ccd18c644b91988c5f369c0c48f6a8c5737444c3907c8bef183c0c445eb877e382a28cd279237214645328b151c250616208818510360fba2ccc24519e102ee426925b243202ea236c2f30a4611b22c9cd3f1c1d14060ec850080830f140ec80408b13104c1de8d0d265a49322b4cae9041915266a48e468a3f22cc2d0426b8e7209aa28dcf5308220cba28cd17d067a3d7222cd191099a3dd20c1c3850c1a060c22c92970cce193a283c22d03550a061068d510502287a280c3bd0e6a010415592990d66131c35d8797112101060dc80410f5e131c41e874484d709ac3864247847a096412887b104f6073c42741af8e6a183435f8247035d13de3c1875b16520b9c306884d108e105c92d886f17650d6650f8519148506de0dc81b7055608f41ac44f385e6420a275d1990ca64652270ced50ca63b42240c4e1090106660cc909489c3196c32a91f48927075c24944958c6e347431c449383262ef446543fd87fa17aa246c7612342194c8ce44839dc2194c7724481a3d6194c8f344799efe194c7c144698caa120a22ac0170c5d0f460f78630867700343f241f3867607ca1d8c3b10511049e1e8812683bf15240ef43d9801a22221d3c03f12f10e360068cee86b716241ad437b802e18aa189c5b90ad10bbe2cc84ea85a301e487c402b813e00aa03cc07901a500ee23e803a858f183c09a406b80d63c1a120c65b138d01ae66b806b207d07d6182818a82f716845978d5c805701ac81f80d300562ec209aca4b01cd00ae0fa802b01f21f447e2402b826a07d4120802b07ce144c28f817b060a25e2015c7350c1a10cc1f3839707e22abc40a84c724121a5c94c8be90055090607c8ca11f8d07d609a839701a6039c2ea857f03e908e63078a4a826b01ac0698239026a43e401f8241102a2074904875b11fa442209ac0d3176208e406982d1058e04d421987d12546446a163c43305de195488682c713a2202c249887485df183439a8433007e062c928830511890b4611c803f01a6264a11cc06b01a608e41d38783206e0cf45d842c7a1fa0cf48864239a1f244cc89a86530471090688a8985224d08e65129108828732dc0a142118ca6048a035d0370a1a034c0359035041e00fc4c9406b81a601ac00680e7206a0cf43c190470ca6177481e8b770afd01ae2198211001a083c88090f31a721044951806b077e329c3298deb098e188c87e4211801a084487a911122460cf43c18657224a00fc19a911e84230e24108860d0472292c16382410f060cf487990f70afa35a42538d491d2d0906168803f04810b46896865122550b1e107889b048343fc32890fc847300340738433041e43cc38f90fa8423084411c82410c1e13940cb8783067a40d2120d0f7225a291c89742398866083c87989ed2545084600680e70866083c87989ed12f643ea107c4330901072e19e8164832f0d7c89d8653226d034e0cb8f070396065c0f181972072065c06981cb207e40dc822820f203e084481e81df208e195c17984771a82486c6e483bd047a1232108c2ef208e4ce444d865112522dda107c2ad10ae411c177903c81a7034c0cb8f0681a7072c0cb80d303c7143481f40d38582072c0cb903f207240dc18b88bf051a084400380011b920b9c81e83bf086611543b6875b0432085c11e821b10f6073c01780d101a639b492a80968397335c0cbc19703c60904160828d03960bfc3c9899f051e22fc160800d1e9a3d2c11c83b1098e083a11cc8bf1b3e15247ac82c119160f547aa86a51de9083e7a686c91b3d072e0f182410a92065c10882c1051a0b9c18b8001133e072c14788bf047200342c98d09060e136c359836706d2095443d81cf041e17f4119863d0326117423984790f4e025c90c82c7042e3c2a120c1e3032e090418982d11e190ce67b886571ee50c4e120831303c6065c0068f0d1e1e3c6478d86570fe611dc71f84e11b350c4e0f1819703be3c3478582d1928a3c42120cf0b03c7078c16089610719078e1c681970482078c42b82ad06720b4444d8657128a41da168c2ad04c2228a0f9d1f30ca647da0f1c38d032e09040f1897903c60ce40f988a30cae1a3a0f9c1e306720e240f9860105a20c4a19cd08b128a41d2189d073128a42220f9c60d254a4ce40f185db12760dc412781f306720dea0f1c1df062640c40f1903286270c4c45143398a261e142198338871b065c120838d117e084482f8dcd0e0e416a1d8c4a10a361ada1c6c19704821594156885720d2419c177905e86f700342528c1711110c4e07b8fa10cae3e7a130c26121150bbe32b889a8483065c006905d0f26065c006905d20d60904175c94520f10906006908103be078c841421185820a342a48239133e215c2bf83070626095463e86b30bee21ea0f1c6571145077e306800d0a7e15f46b4878b111233bc27f85ad0b620e320edc00d20b9065e0ed8f1303c6077c0ed81970f86090410882c1133e22fc146828f05ce1d243838e088423065c0ed81e30f86077c1208211233d) (q (ReplayFast.packedGroup 6 0x14ac29a87cb0b7e108c04c829b05120aac3d64099845a09ec075809885270c6405441858bae4a5a0bec0f71e5102a6009804b0ae2011e05e8c8119f2011c6408013001a0eb458c8295071e09ec363819d01d60cc45b98054808f011c6408cf9071202f458a80130096003415884d5015205f41498331053e0a2c69882e703090a4e00682bf051a0b9c0c28a25050227120c2cf731e4a3dbc7b48523030905f6009804b01520ac426a8c8119f20e2405e8b15001a05f41498331845a004c14a838f04f606740758d47000e06fa149c4c703620dc414f8a7b1ac60de415586af0b9a168c24a417d99021e82054c01300960ac426d84d5008e320467c8695017a00346108205029e0a7c10d822d19da0cc415f873d051a0b9c1a38217243202a43fe884c8153085c3e08779100a486415884c707122c541d083a3076e0ee41dd805501a203b4148854f09e609141078437015205f41498555167113ce42684c58f86247c5014047990233e41c480bd162a004c006856b008e0eb458c82950aa20e3c13d822d033a03ac02a809907b72dcc1ed4047809632043d080471a62289414f8307098a0a3410782ab09e5131626291be808f3d9c7ae8f230d9203cc1798523008e285a2b5cc81071202f458a8013009600340a7821b045a2c6415f88a9042e4864079906b041e41b2079c6c9109902f607982ad01790a060068704817b004c02580f3075a15ac0d882811126134c27487030a5614d43e585bf084616fc36385510026003438b837705362c9c1bc89710c720fac22e80bd0f891c5e13d822d05e202646bb8484850303cc1d6856b0d8e004c02581b1190208b417882e50a220a0414281a68d8f004c2eb837905361b1a2b5c0f30633004c02587e481e7004c07985d706f20a7c14d86c700260c6415f828d05fe15ac025800d0e2e1ff40068a251e1d1c5e02587170f86280c48f820f1f2d15ae00980f30bae0de414f8319057e0a3417f855100960ac426d838905ce0a3c00693a30fe215ac25384a30a9a0fdc4cd821b261e1ff63e18f948fe303cc1c483190cce004c02582bf051a0bfc15884c70bae0de414f86ff068e342417387f10f863e743fbc6531f411fc62eb87810f0620143ad83a3042e10bc10d863d0bfa06aa3f3ce190ca638723efcdc50ca637023e1c0f713951cb66ee86531bb115465dc85508633004c02581b106321f7c2b847178562131c3c08a25100a0e8465480f71dee11dc6cc4319802603cc2eb8379009615c417f87c306320a343e582ab16e60a3c2b584a7094214c40de8b07101d15c6269800d06220ac2269c4a314260f6218cc059069218cc17f87c3051a0aac009804b0f9603cc0de816a841b1944491416b96e6175c009880f039e06ac042816b098e1284284860881e70e24009804b01e64e8c10685cd063215c41d5852d0e5a320411684d30fa2108c23e84730b7e1c5c4fb47d193364b440ad80e304f5134e1468a7b027a2822262c6532375127624e84d309891cb607983190ae20eac296853700260e249d1804b0362224c173813d0f9616fc39647cb801a33a2396c4231336086c0de930e8ae303cc106831900b2004c1c493a300960d9431982ff051a0a2c1a8834d0346058c07280b712e115ae006878c86330164009804b001a0ac418c83ab0622163c640854d045a0fdc4da43ab80260e249d1804b0946276450983f70ae20f641d5899a86330ac4006836706310836079801300960de414f829b0ad60834116827b0356038c3ed827302c7057402c809702c6108c25184730a3304e4065420d8ad6004c1bc829b01e60164006804b03620da41a4863305fe0834146814903560aac15f834d0a260214065842f0a3206f42e5924707e247444d58e1e8a330e240de85cb0f062024923839f07e2160428c456b80260de414d829f01e6003402582b105e20c663f887e685e30164009822d05e209ea079c01303621cb418c87df0026012c1588367001a1f9c1b483650026012c4fc8a1319b203cc1ec8163057e345a18cc013001a06c43e8831889cf1fdc3e58f5a86331ff425084a30b1e00342a685b908ba15ac1fb85b70e5a17342738c81045a026418c80f289e700345128d2509e627123fec00d002606c43e8801303621ff4145830706de1ada3fec0130096284c00689f908ba1cb42e6829f0536068c0b1827b06330c6413a863a8fef3d6c2928f6d130e368a396c01306f20a6c006804b03621cb43ef82b10fee1f9e251858f0a9a16dc3f347f783621f7c3f8c2b1001a284c27f87e78f42139a396c01306f20a6c14f804b001a09ec11681ab04fe058c25184a10b1e1f442a68bb90fcd058e4fc8163257a1cb496841638562058c49f87e787ee02623f2c30103170a341a8860d03151f7e00687d1804617a23e4c2bf09b60ec23e1c34905fe14dc97947bb9c72195c71b47b18ca2194c71d47af8a4a083c0f9438f84f608b41c747a1857e1cf43ee47978ca2194c8f14793851e1e36841907f03d31c4432981e911751e1617f828c85c300441028d79029d045e8f4900f0f324392026c011040a053c610884f009a047c17081168edb39344538e8e8ec307644cb475f9fee34bc72e474d929e46423a4c0010006168420b8a63047a1d349ce47458006109238fc54109351c4e45d84b50ebd1c3697e8d568bd70ef42f547078432) (ReplayFast.packedGroup 6 0x182411782e10c4e189427881cf036f0d2417f80cb036e1ebc93141cb8bae0de414d829f001a0e2404c827b03fe192c0d586f50c0e4b2436789f7079a18f43768475114e0f720bec259019505ae3bb875b01e701cc0948b28808b01143eb40bd85e634f205bc4a70bc102a644b8e6881471efc6c640758aca02a44a68011004600341c480bd016e3a2c03a9029011e3c94051836b030a03cc4f78538814700344e28a2480eb0034863894d21b23eac25a80231d16104c67e83950a261fec25289d92432211c189816b014601d20b5cc7b21b902de054894d017a40bc05e80a9129a0e2481280b702d640a45db853f0f160cfc4ec84c707ee37d421783a3030a202c19e8f2882d7008c1c4816b1ca616240c28fae82d7083c011894d002212d4193816b0b1240b20b5c76d077a33fc6a084c711e627c205bc0a9017a4094011816b2052004404780b702fa194c79681cb21d505f65128d41077a3ca20b5c16b02fa34bc7da417d88261c4c819416b9d2a394c0b1c4110e25042619a87770f3102f614080a9017a253407b8f9c817b02a405e859d0712061408480f702c63e5c29f836b0afa0cfc07984a7202a19446a441638b123e6a084c389030a008c08480f71cc6058c72f410987120614011820f01ee398c71e83bd002e350407986511ccd03ce58c83ad129a004464088f309b6229413d8cf90a5607f41be40bd81520044011859d017a03cc07b8fa10ca622ec2e58d41144a48cc92383bd1dfe2804047900281e703dc73482111cc502f60a7821b0d1e0bcc329930e8153042407981090152008c1c49025017a0c9c0b585d9252d05ae74890e9067e14fc2c49028817b008c0548109204a0c9c0b580bd0cba20c425a87f90ffe201450c84c7094a1e2c4798513205233f46b08e9282d7003420a8daf1b0e379c3a0833f0ff6144c29f881718ca40a2084c1090501058e29f833e821302a42ce877101ee02f60118e51077e223424d8513249a3e5a054c565015202f4079c00d204d02f614080a9815203cc08481b1017a40ba084c0230212127c81941099b5e361c6f486530e2635045128409082632a409d902881e74094054c1b10b3a02a407b8f9d017b4ec4151828b068a0c1c1b8836f063e0c8c1538569058502a607b87f701ee11dc6d640899d82194c75f40859c4e475428b91dc808f175c27d82bf0dde00ea019c251090a032a011c0130096022415680330712008c58a80a909a6150429b87cb16e614140428937001a416c2e587ff008e461c7ed93a12315011e28d905e8047022401980130096003405e84d30a8214dc3e589370b961ffc01191871fb6462c9d0917a804706c400980890bd200340118033008e175c079829f06f1011e023905a81e7022402d86c7069218cc17f828d055605aa05ec013009606c404485e9001a008c6408099045a0eac3e885410a5a108c07292bd02b61c9c0b140ab9c1a164c11d8e10811300cc2b240478bd6350201dc6d90c0900ce009804b008e1ecc02e80330a821b8c4ec83790842057414d899b0c6608b2019c04700261ecc0068d6900960e240d88089162a02dc01984d30a661f2c5b9850500760a34145889305560d441a6829f0aa202f4292880f0c1e18fc0e7842f04da01544cd80d1043602ac7878eed12f605f2055c0ab1e460bcc7b340bd8562289201dc0130096011c6b480890066134c29987cb0b7e1ecc173813d09d200ec136899b043602f201dc60f016e0174009897108060de401d829f053618f41a3838e817b012c158930e8157085c3e092190ef203cc12280aa806701740098c8100660a3414582bf053e08b4084827a8067320405b805d1ad2004c0258033017a08b43de83068067320405b80130f6635a40258033017a08b4183829f034d02f615f834b0fb902de1c485d702d902260d8804700261ecc0068023011206c402380bd1ad2004c02580b7112606fe183836f052902de26985330f9616fc3d98d6906d22c9c0df828d06a20d3405b41bf89a614cc3e585bf06d22c9c1b287b31ad234241a380b787520a4c3c840898026175c1bc829f0d8e15440d88047017a1ecc02e800d009602dc1468351069a022401140b7802606c402387b3001a008c00985d706f20a7c3638347008e35a46848551036202f43d9805d0096022626980890fda06fc04d80b707f218fa158c7c3024d022629985d7002635a40d5813b01120a4e2bb86a8817b004c3d98d690096003464080bd05260a54145829f05e2008a14ac307053e1ada149c05d06ca0afc3e4855105120a341d884d5195a107c37f83eb080502f600987b30bae1a12023c0bd008e004c0258389162a15144ec853701521f2c5b98505010a00346bb85bf0a86016c0d884230526224c39f813d0136290c176863c85270da417f8b2708960a32042c05b184208140a7829b00aa08b404286328153004c0258389162a15144ec805b001a320467c8099045a053c054828b053e0e3c13d819d01d6025c1ed805481530be409e827b01d64af204cc2bf0f09011e05e80a9075a154402382931a620a6c1c7827b0132067407583f7084633e423d8054808f004c02580bd008e02a41d6855107122c5400681b10526224c14a84c7094212944fb89f90a561c0c2748d77084602641bb86f8852b0a4c1c480bd162a011c0548327075a1544009804b09a6))))) (q (q (q (ReplayFast.packedGroup 6 0x80c8e191d91dc2175c0088205109e053c170811f0c9602b44c0860708f20edc69c420398420a3c0db84b503d105de0118177238647647178199143505de0118177036e194c38986b9041906de011906e835b175c14d82030359048601181b70242476c8e3920123fa12d41de81991dcd06de7fc8e611fda028c0db4121804604848e191d91dc247e4209819914610486011820f1dbe04848e0420f804622ec919906f0e2637bc106c4131d9d06de222900a8337475c35c91c082ef38540908d9282db03e47cd413f81ee435205dc0230331028e808865320190216011906080eb008c026c0f712b5011e58a8f128077008c8424033804605dc1ae8023804601d41408033060a4d2c2a185e710be2424051403380ea215c01d81db001a008c01d8033129a021402680470946144c91c813f096a02ea023c00d004600ec019894d010a013403a8011114e129c0b692390a26011a026d1d303363fda023c2810132320413d81fd0a16242400888a70286011c00385d70099066e76691d5028b10743894047914e0034252814309fe001c6a3403380ea0a04662803b001a008c01984a30bc2144c023917b230e3adc7ed8383231502168da91ad1d8634bc8d94047804600ec00680750502331401985e1027e128c28984a1036241ac04280bb096a1e34147828b0512051417f82370b7e320402340bb8ebe3ffa042c00d004641ac09f80bb010a12d43af403380760034019905c82db00340b691b31da247841f191de82db00343cb816d0a923d6a0b6c00d080e34cc51287ff09c21e5c0f98a01236500ce03a82810046242466281b1006605b402593b10546000c5748633046d05b6019800d0076129c03a8023036227e43c981458bae0a04006828b05120de417f8237190209b413d864b0dea181c36783dc827f003483f403380ea0a040118909094e331401d800d0176012c9d885d905461a6499e84bb00060aac1458d3118c61c8435686ab0c660514252827b0a6e04fc0198290828b3db47ad83e11b4502ee006906b20fe420c329862a810b02148da40a380be051201dc0a3007502a69d882a30d5a4cf2051c85700e900ee03a8281004600ec05180a902da0a8c9d885d9017505b68c091951d7e24dc4b540a9804600ec051807520ca0a8c34c894d27620a0404c8c8104f600342138cc50bc24cf457484a709761ab435582cd094a14dc148864d20b617ac0cd40a38152008c15180750bb24ec40518281017710a4151828b05fe17644a693b100960a040068389198a318c2f0827b04da12ec3258c7f0c0e4b241ee85b108ea2e1431e40a98076028c05d9073037a02a205dc0a300ea008c0d881b7052502b620b80ba814701d401d8023014605b405682a31a620a8c145800d129a0b3434c93b105020264640827b084e33142f0933d094e12ec35686ab094a14dc5b282910c9a00cc384819b955210bc24284868067111c01940ad804601d40cd8011114e08348f68edb015a3de2106c20f1e2d066e844819b077a0cfc289924d1cf9066e1f78e3482db01d41408099190209ec2eb81ff02da0a8c365836118fd05b603a82810132320413d81ff0bae003411d864b0dea004430386cf07ba0edc4fb8475098e13ec177863d07420a3411e8975100d028e03a803b02da008c03a8281001a331483993b1129a0a8c99e82ab0d5a0a2c35d84a505ce41c428980a30b5241b2051cd8d014617020b6c2810132320413d81ff0c96035c839403b80ea215c01d412188261c4a054c0750242008c2e58a250ffe491c0cd85cb248e1ffc23b8d41077a16045008d94807700ec03a80a920b608340b68011114e1a9a106c65320d102ae32e820c815300ec03a8121004602a405585cb144a1ffc923816d03370044453868b0eda28047bb416d8b961ffc23b8d41077a16049d08dbe815702a403a803b0046194c0558011114e05b40cd91f1015a3dea0cdc20f1e3505b676e820f1c9d02ae329908d07de3772054c02320da39cc697907680770e242eb816d0152175c32e8075004606c4055801105260a6c0cd803b03970b8c9368838807700343048b73007502ae2eb83890ba602a432e80750502008c1bc828f039624dc2e58781101202ac25384a1098e14c41d08949076e0aac3c2822e8157197449b85cb0ffe212c42886730d760864055847704223f6210cc5d705c2081437a42119062416a0e5c65d047502a605485d70cba01d41408023001a320404c827b03fe192c0e586f50c0e004436783b707ba11d44fb85b9098e0bbc27d89d9074218f414685131006201c404823d05ce48cc90c82190cfa250431840a98046197403a81b1015208440088293036e3ad449b8e590d72362a149c28105160a2417f8237905a0b0c2d98377046d084601185d70cba0de411d828f1d6a22e410840a98046175c32e8075050200346408099039609b413d80110c961bd430386cf076e0f7423a89f70b72131c02382ef13b20e84146863d0a26200c403880505ce08f491992190f0202a43a0870685030a7c5d7426d833607fc2cb423b8bae0de403a8023039606da108c1e91d8106de10889f914261f2c2eb83890ba60a6c14f807500462dcc284869d0c06182432586270c4a073c1028cab036e09ea108c29f00ea128c25085370a6208445b987ca8423175c1c485d300ea008c34e8d970c06) (ReplayFast.packedGroup 6 0x2de06380b705ba031c05b80f905360a7c017811f012203ec72984f71f4d047e17282850a21024632c809081b300bc97b82ab060a031c14f860d05ca07d439480f91b8236fc3518dc2818f00bc9cd8023005e02dc06c81b7017f18a408f80bf018d047e280908e81b3008c25f40c7a3f247ec8058651033502fe05f80f7201a1d8480740bfa1c61d8487240b7805e0c1497b829b053e06c430682e5010b10c40fa404d85460a2c9d885d90e420d0c39285b70399011e07c80ba80872a74065403b8f060ca4424402f807603e40178f9080770214017c0430026012c01d803700760e1c0238043005e02ec05b8b15009902ee32a865b203502de01d860f008600bc02e80b7008e406c7ff8ff51b8a19540c440b78cb603e47c98a25016e4c5c77c88ef122d02de2e5860f00ba1a246d640458cb60a92021c045007600dc0238043002200bc01d808f1f42196c2bf85d71b4a28949198ef71df23c045428efe80eb00440474043807600dc021404d944a3bb2021c02f008e010c80d8e6908d23fd2021c02f0cb6011c021803b009a3e547c98f9f1f3a25646d6404d8c1e0e1c011857f0cce0694512828b05120b9c15d804d034a0a2c14483450006114c0568701050209ea021c043054a00ba021c03b0362010c03a85d705160a2432183450d6e09ec0df889f015a346203ac37900870a6c14f802f0cb600ec01180430bae02ec512807509ce03e405b8e3c80eb01842298075015a20ec38040bb85360a7c32d87a104f602b407c8a251c7a3be405bcd990e1a3bda056c60f02a204ec22982510ace058431d40758c1e054409d8453151a159c21685b108fa152c4858546809b34f471e404781f200ba022c5d9008715fc01d402f807600bc2ec857e805f06dc011803b0086425401b8013004602ec0178ff9008a008c026404580ba17dc6de402f817600bc0118387144a011a017c0230b961ffc009805d07ce00bc2eb80450812183c09d80ac808b1c4c1c886e123b1010e01d803700760114021404d811e289477e4045817600440478023144a3c4a021c1b7008a008c0268075004604fc01186b10d72010a056c4cd0c5d0136011804d0145011601181b7008a01d673080a31b7a1c347fc4045804606dc01d909500c6008c0cc8023008a47640a28ece808b008c30781891ba900be09091f91c5e00bc8ec404381ee3792017c78110821e0c93c85cb0ed620241e281d924a6134461288ed14ca24141cf85ed006200bc12184710b060b4c21c82b50ec6208a01dc03b04be021401dc0431f2e010c07c803a8087010c0228f9300ea02b463f93b105b20a8c14583450556012c0088013016e39a46e28413076a03ec80b826d1f6902de151828b05ce012c32d851d017e104c6328813103248cc44c86f30e1e02dc1ca40bf80263942056c2a505460a2c173821b042e1f1c923804b002614746328e5080eb3e4c011901112ca0a8c0118e610826012c001801127620a2c6de82ab068a0ed4805807518fe0b6413680c71f5901d61738e610eae086c18f821724921f1c217877500e2337c0688efd25920322022c0f900862594022804300ea012c00880f727620a8c145834505561d5c01181b11baa39e4815841305020ed484786d1149a130411b4075808a010c011804b01ee40ac011801127620a8c1458345055601d410d8c7f039e0b6413681b90f6a1ffc6ea8e790a7a423a03ac02300220a8c14582e7042e1f1c3ff8dd520f6355c73c404581f206da021c04311b6010c02280f91f3a1e1c1524045815a01d402180f91fea008c602804501b23fba022c51d00260e14426811f017e48649468db700362a847d482f3008903662eb8013099a036208fd253048a03666248ef6815b036402180ad01f23e742548e5119fa147415240ada602010a03ac043004601d4009811f0902058c04180ad1fee40142e587ff1dce2a141db83bf200636ec2eb8205099a312c77d4163808641b408fd30101f2047c7fe87871ffd047e08f87ef2035047e1208fa080eb010c03a80d99f2e02b607c804280eb4c0407c80751cca406c32d807a80eb195403a807b1cd101d6254851d19fa090472e4043823e02b4009802300ea404405180432016175c00984cd01b1010e4268783243249e40218fad1892016c77e893311da36f2021c04301b3312477e4075823e02b40119085036e01d40b185d7017612d4009802301b2425203ac3850046080400d8aa100ea083c35842018046066410784110401083e25a882a841b261c8474203896a4242056c0ad02c508068fc91c31c5e06641f4416380464242056c03b004606dc0b18e612022028c0564163804612d40cc882a823f008c08f801302c646dc8e7848123ce400425a86b91dce38a41db83bd23ca175c1028c4b08b1058e01181631ff23fb4808900d0146212442e82012016286c48e82cb1b7908062e587ff1012004c01183bd12f64ebc6ad842f1b7a3bf402c801724ae31a41238177853608020b1c0130046058c8e191d9240205dc0d68203029e086c116841108da438c17f86e9162e0d6a101c023238638bc05d8a1a82ef008c8fc81991a75036638889e501b1058e0db802302c64252090c4b51dce34d40cd8e2c823f008c8428023023e40448e392011dca12d42098199122d047e011811f1cc234bc806411f8242008c0bb8011035a)) (q (ReplayFast.packedGroup 6 0x40fa06cc00500d606c41c49369026a3ef423b80f71be225e491580d9114d00ae0408005007200ac19580050b961ffc41a9373226500ae0408039000a213442385cb248e1ffc3ba802b00d606c41c48477103e039c6f885dd162a3a7c26e841d11ce4e72063c06b075e3a92040c0fb000a00e408d903d071200143a88411098e34346a58081055a18047e0897881030e24002806b01022c546e44081800a01ac19a875b0eee10440d88427046a02040638225165201cc173814b02520a34145897905ae017c18540818d2a020208dc0050362046c4c9812e823700141b684110ea2131c6868389000a01ac0cb835f07de04fc58a8427046a020205bc0b7208d02063a884d5066a1d6c3bb8411000a39b408d851f044a2ca40398243047e2664173830d01020a343568af4827f13646fc412f89ae44ba096c693238a195c8e34121a4ba124a08ec10f1e3500e601c800500d619dc786408ba106194c83f404f800a01ac0878f1b1a620a3c045821f0e563b9201cc04f023a41ac837812d025e1e7c14682ab00720482097c10f07fd04b608783ff0fe639ca090c95725c100e63c0880f100a48240e781bb189608f41db8038823f043c022411d809e03ea08bc00519ad03ee00283a4817f234c21e404f809e02fa074c3890c1e0544229813b047210fc29984e2817f0e2407d8b1501d202fa07dc0bf021e39cc096907481d3043c0b79074819b005c14880e90915031e75186571d4902ae49180ab088502b607b812681271e5c8f0865723bd02163d887ba809f0214133804f00c20e240638093162a2a7c67c844900ab005c03086990a82026442f875505f21104148827b080203a423d80c904e60152049c0930712183c229813b0216292c05687590c6e1cf446440c787ce00140d882c6810b013c042806107122c5454f801702a2114c09d88570a5207e2042c04f010a001401f885706ae0aac063895d1b9d0216002803f223a44640a888570a2616bc852404f800a013c04240919cca194c7344085810a02fc04880050b3a25844bc89d50d32073c0eb90710c460b6c26a83c6812303ec042c091010a003c06640d9800a172c3c18775248e1d6c7368749207902460488389162a024406c80fb8126275405f4093800a06c404940d987122c54066c0bf1146031e39787e6817f001481c40b78ca6410a048c085000a02440028e73036240e410f8961055635ac049c1cf02d22b3c5b986da8123229c2ce8978810b001483988f720ee194c57288a3172e41b202dc4a70a4d00ee02d80e1002e116c0b9403589620442019c54513b100be02c8092800b0014017840511a6001401784050065008e0098506800b008c017803b000a00d415181b100964ec414583ad00260c0411b40358546175c57485610b0a02dc1ef82c50ded0016017803b006a0012041c5d703fe06ac13e85de800b061400281ad075a020c08b827a8107175c0ff86f50c9635bc3034035810600bc01d80111842053c2eb81770bae06bc1808035045a1f4c08e4083805e00ec2eb81850c1a1cd40058005016e1afc0d683ad06020a1413d92990d6607fc32585030c0e4b5c31b403b805e00ec020c5d90546048201dc02300761d34011803b00ce0104017905b010a03ec07c8fa71fc63f840418fe4810b467c8ce86511055020e62c8644807700ec0208023010a173c0488213010641b405f811f200902fe01180850b9e010401d80f90121020e01180850b9e010401d8091017e020c07c8dbb200a400c0669006817f00ec8364091a3ce479480087a9236e12d451289871a923dd47148b151dad00ee02080c70076036407c80fb017d00ee0428041018e00ec008802f031a04bc3c08a2510fa24342e692f703ea210c15587291eca3d8c6ce8f60807700ec06c80f9012205142e587ff01f64ebc7d7403b8b9a00bc0c6812f144a03e46db8ff31fde00ec5d084351fd104be32c86550e85031e020802f004604fc06c8163025e0584063412fa01e04bc04e8a25002e3bf2063c0c71055058e8e288d9144a027400b8f5e827f010401180d920de12fc09f900b025e10441f4413f804612fc837813f02c312d4358413f8046010483780c70419036601783ad03624bdc5d38305053603641614041810a010401785cd0e6a07d42b2411f88d2289472f8b151df502fe4df8fb0808300bc1d682e50602047c14482bb04f601040fe8011034e09c41ac4041805e02142e6873503ea234c0178085075a047c14482ab0b9a1cd40fa80231a6212fc7898183017e46bc02091c0823f0a6c08f4085805e0214090d297016f00141bc4085805e0a7c14d80b7010a0e3c08bc30101b31834135408581b202143b38085005e0a7c14d811f2736036497b82ab13ea03e47f18fe112623f6a042c02f053e0a6c08f80d9010a0b7408b80f901f613dc72941178cb21b5a06cc085016e0a6c14f802f0c1a047c06c838f060209aa06cc02320c200bc008802301b21e0c2668777022e421427b8e4b002e027208bc1171dc5036609780c7818e194435840c781ee4392042c02f25ee0a6c14f81b10c1a047c04240b7827e02dc06c80c705360a7c017939b023e03ec7d88faf1f560bf47d940b7816e031c09f802f25ee0aac009829b053e183408f81f50122048206cc0c701b204fc0a2c0fb1b5d04fe07c80c682431ce411689c30355) (q (ReplayFast.packedGroup 6 0x1f63ff8a3680ef0ef4639405b9f9603e48a7405181ee42e2027c0f91b65011e32d81211b49007e329910c8037011c02d8039003e013c01b8051144a0e14002807700fa006c550851480fb01444ab8d9a80ef014403b807b1e2101de0878e4f12ee3922028c6770cb60472027c039006e013c00f804700b600e4028800d02663dd2027c039006e013c00f804700b600e41c2807700362a840028979001a043c33b8f831eea32241798c0a80ef003433b872f1b4d013e01c8037003e016c0238039001a013c00d8e79001a087c3f4879d128e3dd2027c00d0e5e043c0438e29027e03ea00fc0470072007c027811f12ae0e1458a89fe809f00e400f804705ee013a00fc039008e016c00f88a3021e01da00fc05b007200dc01c801f008e003473c87e90f3a421203bc4910cb63a043f481290ffe42341c9844d0c320edc3bd405ba60200e4023804f00b600dc087800d070a00140d8801b154225e417b8077238e46dc8e0933100fa2a0a03bc05b05ee001401b801b070a2a844bc810f001a075c8e38f5f05e61662027c72f009d016e02d8077021e00340458091043e47047af83d711f6489c0e78c05159e04b2048c00d1d8d022e0068e79140e3d7a043cd93140e369a03bc00d006e043c02d8be5238e46dc76391c1043e075c3f98a5518621e9c37388471765016e027800d03aa283473c404f801a3752023c117007200141cb81e2808b107447386cc807300e4451802b000a40ea01cc02b0bf600ac01c8045021e011c027805b05d601740858339080e1ffc02a854109460e34253809080b70bac1c48b15021e0154337872f1c4e195c712404f809e016c73a821f00ee251c23740778a820f9403184a310be050c17c890880b7013c0238e750fd21ffc05b80559f2a03dc813404f8fd641e2023c10f0115011601580050a1900d622b84b68057016c01588a2806328ec343402b8072016c01580350062013c0238005007e011420380550cb63c6a02ac387047226a47be4045800a00fc022804700ba0e1c3078239043a19dc38a404f807200ac02d803500620e1c58a8005007e03643978dd50cb63712023c005007e028c002803f023500c601888570cee11ba018c031000a00fc019c10b01d100c601887b51162011c02785410065011e002803f070e2c5402a8357055606e40ea804680ab001401f854109360efc39640319162001401f8387010200c4027c005007e0d5c155804f12563c6a027c60f000a00fc1ab82ab070e194c02782211a4e238a027d01301ee43a2018c00506ae0aac3ff876b09122c5402381d5077e262c01886fd072215643328086808f1f0c3ef40358072016c0158387008e015403b80bb009e195c32d8239006a19dc7be4035843e1fa43ba8b930ffe20241de84c30a7622441cf83930832106c77e8c950b0600d205dc077000a00fc07f4077916201dc3f48081070e08e433b891f1e5101de458807681031ffc40480630a82129425184c7094e0fd203bc3870c1e08e4060830280ab011c03b87e900aa001401f8387135208e476f865b1dd1015603b87e9008e22c41118055070e08e4040405580c22a7c0238223116201dc3e380b707ca15040ab82670e3e217c0e78cf9076e0b9c02a8acf0092365203bc0470ffe02ec05b82231162018432e83870c1e04ec11c821d08120eec1dc87ff072a12243ba809f0102087c506807100e6074406e81030aba01dc3be408181023a3a07fc0ff1cc2196c73440ff81f239e206cc12f01f2375205dc7ff00c2183c09d821d08120ef41ca838704721dd4248900b1dbe040c53a40b780c21a641f2854109461d54253844101232fbc1ca4047808e183c002803f017603041ab82ab0122087c69384c481231f0c0484047816e001401f804708a60544307808f000a00fc06c87ab0f6a03fc0608357055606ec11e828281ff028c241933b2121036609d840902a2159c30780610ffe0e5425380d9153e030425083570b0e033426a82b081b3080c05140b7800a00fc396813b08120884577405b800a00ac01f83e7070e00e40d880e70c1e04d405b806b027610243078061070e016c2e5868900d62c5448b8df7096a36c202dc06b027610240a8856708a6183c216891714be215c02d8356816f001401f80b680b716fc32489f70b9218da015c0d911b600ac45180d9005600e402d908504460e246e9822112c22c541558d271e21016e0a2805b1cee42140028235084e03fa02dc1450cba043c80490011cbe19e432b88b1083a401c8018b5100b6237207fc10f043e0984133841d19f2266407f88dc828b043c8448653211904fe2f889c11c5904ce087805112ee3e0a094c4130931036601588a3007200ac4a280d90252043c4b381330cb606044e090168267404480586571382403a094c0390056251409480d8825f07541df8157072603fc0828768825304a4087841101f2130c0998f830cae04ba099c245086629da097cf8113823df2094c129021e088420889d501f22bbc0e78dd518960edc927915d020a22bc37290948253043c094821f082603e42618aef043e027c475821705ce0a2c14786d3212904a6087841101f2130c2e289c11dbd02ee08d80a38176028a08dc0f9033103ee3cd865b0caa38e206cc8a3021e2514023810f0331020607b81328057001401c8081005603641958835000a) (ReplayFast.packedGroup 6 0x5cc65d8ff71d9a053420e89c882e740f473b908720be27f451b410982d215947c681091cd905c60b182b2826f003409b805482df00348264137826e25e40b7800d209e039c00d917d1162464a0b7c16f106d04de059885b1442095c3e282bd0e9e22dc01e813682df16740b4c9450ac9058e00d856482c3131c289923e82b74b8470a41598456352408289ae82af212492e822b083a35240ca866d15c5052e2d885bf0f9505260a48d911c5212ac6a441498b961ffc4d68d931c5a25043b28d34828f104c033414580163aca0a1c41d1d55020e0f8808280571224015413f80021f4209bc0b3110904b610987a881330d9c04c40fb8c2203ea094c005074d04962d380b28223001482740ed807212e2075c6550731038610285d70c0e192c17040d58b3e166c41040cd80f240d205dca2b127a25a2007c007003a0cb400781790b5a0562059c01d01a5026e0028dca81330d941a78352812f0264159406da09e006c8c340678952195448b40478a86229201dc0f7216d00be1128ba3072a1fec3b99219273a337c10a8b2901aa1e2419988ac8017002c58a400f828e16540a0400b871204a400580050165002e0058389017d002e1c4812904ba00bc035811b0016019c00d905b070a003c00d905c801f0a2401d82ab00360e242198047001e466c3608c2c801f0e24219828b05120d145d7801b0012003c5e992a2801f003c15d827b01d6081c3dc40478076006c65090688077006c1c483870e99002e00d802f023601ac01d85d107120e1c147800b085e019c036919122fa46640238da5232620fc31f863b0c9610ec8ca829d06a21e12036c01b070a10cc8c7838900360e148c4851d0cb621b48bd40678036046c1c483871e9e3d447a587ef1eb1002e00d802f02360e241c2838700163d3c7a68f511eb2196c49a400b80360e1c82f802f023604b400d838520ba00bc2e8801b023600ec007800b0c7e18ec208838900120e6c90683b7091a2f4c5c5873d0539002e017806b0036330414780cd0d82046c1c48385070e002c2048473194e483422e84c7091a2f4c39d8be904be466a005c385070e00bc6bb80bb0036046c1c4800b001e025c04d80ed01d601b41bf814905fe0a7424680670ea62152066c01b023601ac1c4812501c204b40ca87ab248e0fb408880cc825b006c1c4838522f645fc650918481770a3c00d8cc1005e046c03583890436049407080bb019a416c088c433032a102c20787a50f5649744029247109221d41cf83f117a613b424b857b0d2a34ac08840cd870a417205dc11b0036086c09280e107120e140668433231e065441380ba819b006c10d811b019a0492070c11b07123d440708f58824b0e241c39191233203866878194819b086c09283ec805f00ec004800b001e0384062802f06ee033409b87db04f21152066c02f06ee002401d800b01c203140b89257085e0e240948385001e0a2c4c08299040e025c20480cd025a04fc00d9060827f453c8ac83bd22d503361c48385070e0334096c25d022b006c12f40cd819a006c8bf91891546466a066d14f183a4582017c0090076002c07080c502e2003c066828b166a09ec0ad8325005d0336004803b00160384062800f05f204dc119802e807704fc1bb836f046604b41c4812906ee096c01d80e1166a002c0078097257a15d409b80cd022a0dec16f8374827f04b41c48129001e04fc12d827b05f2056c665802e827f0024007827301d61ee2096c34d0f0904a62e7856f00f1020e2eb80830bbe09dc4d9411f853e0a8c08f867b02520a3200ccd07002200640f78117053e1ee4215811d9a0e1cc40e441179a0e045c144881100a60af4116411393f60fec19d40818c262e443fa40398072050c78b4039825a04fc0a58f09003604747ac86531092217468d891f1e421c740a2800500d63d2c01c81130102063c46f8f4e8297034c08fc1f1023d04fe096814b027e13f4069414b82ae052c7844157825a00340698d07028607c42eb85df039616345b986d482970474002801b00d6050c29289571b3d04ce32987a2825b04740998f0901a6050c78b814502960a241468a7b08563c34384812d0a4a11dc77384b51b31052e7868f1502663c240a1811d058214940a2884924663c5c6f78eec828b00347874133803600340998f4c8287047409a813f9e12006c785413581a622f42ec82a30bf20a2c99e83430d2104ce002806b00363d2c4588f52825f4ec4151804d975e22f4160804c825b19ec094c355069607ac43d412186020bec0f54039801a3c2401c800500d6194c3888d1b03d221243c1884d12ae2024253883f24f24a3425184a10ce2144c26384f5112e1bc41738337051a0aac0908f5b074206e40dd8b2b074611841e781d104922032090c1e9094e12842518513112e1c44329884d251a1bc419b8849107e19c427a8747098e497468d8809001a00e4002806b096606540c98229044e074c6608f4d06c60e842f783a2823f341c18b82c1133e21ec3ab828d06aa252c33d411d855a11ba022c22b0089046e002810f00d5045e0f78c1a810f021c89f40ff85f20a7c14340fb976e170c069403f800a00fa074c0790022304206ec57301a5036602f80c88177061c2069188816f196432a9174814703e47eb40918036416a045c01b230500ae0158bd2810f0014882810f231d)))) (q (q (ReplayFast.packedGroup 6 0x129c1ca87ff1ac2430c08f90b10252346c86240bd8946018c32e84d3094e02f425284c7023e030c0029048818710741ca87fb102e1034423877319ca40dc6a58044817b018c20e84a7072a1ffc15688571a364662031c02f20ca018c48d802480c7035c25e84bb005e01bc05e83bd217e05cc01a9193094a018c307869a817b05cc017806f001a02f40d88005093600d445880e6817b00bc03780bd2326215c85f40bd805e01bc05e904f10ae42c205ec41d01ae129c1ca87ff005e01bc08f8ce5098e129406f80c3017a03cc81440dfa18615048cb40d7883a035c1c887f9100a4d4c25040d7805e10741df83bd01ae1c3c06f91a31c1a03d4310821b0456053c88640df81ae1c3c1de83b7005e10740708621045616940b9841d0e1e038430d86410942128c037803501be01bc01a858f001a05fc30140e18946144c037838910c2211c9238c65006a175407085270df6292a070c0e10945035e1de802f00de035c4308847248e03d4251851318ca00d460480e181c2213207ac861248e01bc07b40d7805e01bc06b924701ea03de86084a30a261504632919481eb0ef41db841d00de003425184a10a26163c63280f50069038607090c32052195c079c53f218903869a585410305035e3d583bd077e0edc017841d00ca035c8d18e0d01c24434115819118aa187c0e7828f0942190430584fb0511035e1de83bf076e01bc03284a301ae03ca07ac5d501be2782079cddf217e038448d8978817b150c0a64035a326150485f402f883a08940178035124a01cc1dc83bd0ee61dd43e388610b422ca46ae861f061e156c132823110d2228438d86e7109900d6017841d00de122405e8d5d10c2218c3ff875b07222ca41dd830d006902f605e8103095902f618d8225083a03d49ce80bd01e6248207ac31b083a1dcc3fd80f4817b0c6c20e80bd01eb0e44079c3bb006b040c2ae8034817b0c6c2ae841d0ff6486459486e714621e2443881a102060552017c225083a01bc1ca8ba30ff21fec40087ff100a1dcc90c884724d64e745c980730b422ca46ae826f08e20c6c2b1833301e602f4373801b14621e24017928f10ce21c4439886b04d24d940d08b3b257202940aa810101fa0adc4d081e505aa1b0c27784f9073902f618d80bc81e70c6c06180bd82621852037c0bd044a107403783950ff61dcc90c80f280df02f407a841d00de122425384a1098e03dc558839081ef03ec20e8225077604ac4318d5d02a61dd43e38b2905d203dc1a04153a45a054c039412b844a05aa07dc41d044a19446b08663261d03d607a811f055d03d60c480bd817a412407d812b0ede047c83381950ca203d483240fb825603ec0c7819592d6417a0c7c11f0256419c32880fb20be41942c8803913ba24ea095c06f20d102f60378005017a04ac887803f220d04ae037810f20d102f600283350eee02f40958a75206d02f619a8777000a1644632924d10260efc1de885d008a40da037c0bd00de062600d8296817b062408f86dd037a02f4832841d0e263e420c4c6dd026a15cc0124145828a380a058c0b10be9061e1b3836f060e2cd20c2c849107a2af42f6912d0d7a44aa0b4c16920b1007e00f910e8307466432b9196830307dc32383d882670bfc68a411f862e0b044cf811f0165021e00680871c0a3f6c8c581d5026505f6154895082eb1cdc827417387ce0092077c27501de347a0b4c65320a905362a09198826f07ac011412f82160092084c24d04a609ea06dd04f176e416206cc01d2745035e2a08024818f00348c38eb90e1a381a054c477113625ac6fd803900163a9a012c02501ae031c00d80db01520364046c08d206902a614082ad025e0a8c2ec8cc5021202a43a840db804a0ab4063801b01b604bc82540db818e006c06c904a818f03d406380d7004a412481b905b055a00341c4905d20d2088c458906326d2164432b803920ce036c2dd4109855a2ebc144852f12a103d606c80c7804a00142ec80c72091035e82f80d70036413a06bc0d701b3034c12b80b30642288442d802507120ecc02f858b057a0f4c66d827904fe005406c80c5088e0e3409c8b6881af04442ec8025018f4ce40974025804a031c00282b31442162c1e840c7804a176406393390269031e012800505650096012806b01a6159400d904f011b006c1b9402592f200942ce406d8036412a012c08d004a002c021816902c640d2021c00d209e01b400d8955220d009608483890c02035c253808d12f2010c01280c7209e006c7ee84af220d031e0b4838908220e5491b87fb0a461dcc0638fc70f32443a06bc5d5001a149c4c440b1801a0c441c64043811a0e2408485d50ba6180400680b105162cd402184470c4a035c10483691126275c1ee8daa808702c459a828d051602341c481090c02010c06b82090dd60da413f80cb01cb07dc0ba404385422cd432584f10e96010c14e40b1811a0e2408485d50ba6180446a80b1060e0d9c1b4834504120a2406b84f10c4a05f206bc5d5001a181406b8681131102c61b7831d06462ba44a8408d8712042430085d5001a02cc42d858b1442277412b82bd131207ec14e869f097a0d0c46a868d0bfa039400a87c50162032c1c6808d0be902c605880f50c7a16c44be40e580b222dc06780e508b61cca084c979001a04dc02c87e102e208d4213859d0212) (q (ReplayFast.packedGroup 6 0x9c0029036801f003c0178564801f19fc01e8027021e00bc00780331d6a46048c284cb22f900ce01e80270066043c017800f003e3ae40449368807b009c017800f004a054409d806108a6215c54f891b0a521024216847f0d5208f412c8251053a1a7c1ea855305561f640dd84a70f6a1ffc1ca905a8067076c017c01b004d00b6000800d1d0a42cc00f90b4804f003c01380298002412a013c0010046007c7374023800205ba00ac60120a9004e0009048801f008c012800f001600040098015003602440148027008500a6000800d010e4412013c01b004a009c0148936804f172c23b87ff1b6a4e84706401580460094009800f0002413c82a816f002a451c89e86510151004e0078023004a134c2898027001600041c4800527460444009842f07d60fc409e88171126062c4f9884c802700040028023004a044400784d30a26004c4f9800110da412a009c3892746004c0078023004a134c0138059000218343f282ad1126025427480b50c7d00a60879036804f008c012800f07ee052c211402380b2109401981510a8214cc229860f001e00040c3895100460a7c17882590c7e268c4be828c8047061c0008357017a0b0a007c00f02a214a4085843f0faa127439484a7027610242a0851307ce058c000905501b6008c1ca904a8047194c3fd928d0e221bc2007c023001e00941c493a30026002c0008c81045a009c13d82f104a2038c3ed813f02ba108c239851913b1009e1b8829f1321008e00780050002025a007c007025e011c0058001001e415482c816f002a43c47e48dfb0d4a44f200ac001011a413a007c01b025e002c032800d071240dc832800f20ba16ec086905a801f3f9c4e98db4800f05c4000c00d023e033c15e82b9004e215c0128015147a0a040038001003a070413d84df00520a14007822d004617340a589d9084614dc96889eb01dd00a608f8027002a033c51e800103860ae4003801d09be0af4140827b10ae00941458379024a173413e8a0f13b100560138857004a0ab406782b9023e00341c480d30166288412b805f0766073c014818103ee0a2c1ec828f0a26005406480d1007a00b4049800d0b961edc3ff92472222207c88f402d805e00b40f987b708ee37c2017c0ab0f6e40e2016c411036602144364015804e047c06782b901a602cc510825707120ecc01481f707b204e428982bd03020a2c14c828f039e215c156842f088e02e45b480150efe00b4012802f03261edc3d58abf03e500be0129039005e06f4928402fa25207cc74f9107077a0612016c02710ae00940698257023e033c15c80b314420e241d9802903ee0f640c0828b085e144c14781cf055a003404987b724a2447a00ac11f019e0ae401380d30166288412b8389076600a40fb83d9088e0af40c0828b053204e442b80b916d20052014c05f0f9e0314223803d04fe01fc6554027819e0af408f80e5004e037406980b31442095c01480b1019609fc06380a50efe2c9c31e85c918be1cfa014c389252e009c0698a21039e037401289790166047c2ed931512021e54217828f004a134c289883703261eac92383f108a1009e08f8027051600a401c85731442009409085708053027c0148041026900a60068027022e033c15e82b90516047c0a584d309d201bc3ca827b0ae20c7c2bf81250bae25c42b6802f085e00a40de8055005a015c838402f819e0af415c80270516047c26984e900de1e542b8827b063e04942b6857f0bae009c06782b90516047c0e5800d022e0b9c0c6814b09a6144c274806f0f2a15c42bf8971085e015400682cd00d210545548d41005e2d1c082812680d301a4868406f804e0a2c06782bd06e2093c9098307024a18344684027819e0af407282b9023e003414f82a30c6a295c13d81cb1442020c1279213007226cc003802703be183c66a814b19c614cc4d189730c7210bc1f989eb01e201bc02a80a70156433402b8de0814f003402a8415137600be5548d410aca27c432f802e80df0034014859d00aa00b60568476805300346c2802900a9009e06782bd05720a7c13d824f023e18d4510803924260a8c041800d14ae154408c8ced050a03941c48571252e18340d1845f0e16052c671845d0a56108c31d899b09e202ec01384651b0a3744014c06f1b9d009e22780bb004e00b4014846b014e24e2067c11f10b60a2453d80d327620a6c06192a5026609540e3819d0afe15c2063c5b90b6215341ec40c390b6034c0f5872304f5010e00d804322f902f61b28367057e05f2052c0cb019e0164655404b8e8a012a031c8b1209100d61de8d610ffe1d0200fc01f00360894031841d00de2b9405e8035072a2e8c3fd87732432211c9ce80730b422ca46ae826306360ccc17a87e30f9a311c1258471014a2a8c1674035844a107433084b3096a05ec6ae886110c61dd43ad807316520c3401a40bd803e089420e806315ca01bc3c1930f1a922b8c3bb875b096612d438c80730b4200d60aa83332585007e05e80c30a8615042898063083a00d40638005003e25ac0ab9106803f19742758683003d031e827819f20b100d605e80c30a861504031865d083a01bc032811f126e28c44b58157006a031c27e91068187018c32e841d00de019406190b1023e27a46a484b51f4d030e00281290aae2b9486240bd80c6107403780bd0946) (ReplayFast.packedGroup 6 0x1c2bc866a800f001400f80270066002408f800100564ec400383bf10923b9c9198d57006100ce01982bd053e07ac5104035800205b48474033800200b42bc828b070202fa017c90f0029002600480d8805b07b45104027a60200048374025823e341c0f885d70b5606a415e829f010609ea002c01f004a007c0028bf0804b00040029050803f00a400080cc803700044ff8dd4802f008406a809902f1005612f800120c100465f8801a801f000405f40098b9e002400782bd1b41003e68385bd053e04da005d2a50369001e0008007001601e45f880168017003c00b80070022002c027894d016e41542e587ff002a2a140174015929a415436f925e801700540038011209e005c6ff800b0059004600f80111ba1007e00a801f0022374a00fc9a51bb6005c4d2801d25c219641c58024801f009c0088015000e413c00780270016005c0168033028a007c8aa4033929a4154075925e805b3aac8a5801f929a051c82a400f800200540038079209e005c016914721fe348c690814522aa104c007801e805b000400b865900f2001c013800b002a00b474b800100f243cc03d904e805b005c00380270016027c32c8783114621343bb913d1d4e211c0224027802e001c013800100f2013a013c017000e013c6eb81f1144100966ee809d1b99005e0008007002a3754000800b002245bc82791431d5e453c209801705a2087c3f487750ffe01cc1ca81031fa1005e000914f129a415432883c9122d0046000800b00f2014c008801680370004828401782ee005c0f788770f72042408e81c4800f0004002801b022a3824884800b021e2f4c8bf80011d7605640034015804a0054013801b005a006c4fa402d8002467a013c001004e45bc0168e30804f009c03a8dda804f000403c80a2802b009c012802900560054019800100f2133c030891b20aa35840338809105210241d18fd5085e2fb2019c573006a03e40194035811e013a019c0111b6500560008dd500020e1c005808f002201e416891431d5e087c44a86570ca2005482c402d89fa01e2015c0010bf500a6000801b022a4182013c0910002009c014800b011e004403c90f3229e44f475486590fe500a6000815a804f022c70d8001011e45540088078804b00940138029005600b4701801b1c1d00b61f380e7005a006c6e6402d9bfe00047008659109622042e58809109a211c2678dfb187e310463983a307820f0c1108b79135e07740f085e30bca187c30e8c030d420c542af885280570004012802707ce00a4073800b005a00cc015916f0036467a015c025004e0f9c01480e7001600b40198035077a00ac7eb8145228e12ac1c987ff0fd100ae00d803f0056057c7f24035a2be006c8c64033800200cc00d803f17a620ca019c001006645648a18eaf00fa1fa2019c077209900b6000802d0036016a016c001005a45fa017c08b22a900b6048925e805301d404d402780020e1c03c8c1101b200446e680271b7a38c47108d931c2a0ef401a8e2f001a171c6f24027800201e4008818d02ce376c32c85cb101228a49704025a0c6006c000905301d2375a011c00100f207c408388790c5a17ca00fc7c70f562eac4d080491a9a0b24184833303cd004e12a80c2801f1ffc9238395091e3192003c25f000d0036000807927620a8c5ea804c800f3f7c000c00710ae00940008857001a417a000c01f001a0004009800f0236226c2c886c4803f003c01c401383b6003600d8001800200348278013004e2514014400d802600040368013004e00040068a0b20b2007c30784e520aa1c4411085ff005a008c4318d5d1cdd00b60098027044200040068a0b20b2183c060801f09ca415402e8cd51f4a144c33a400d8002007c30784e520aa00348aa86510059003600080270066004c110801f0c1e139482a800d005e416429f857d0f16129c263802311ba202c2048143099237d2017c0130ca600ba019c001003e183c2728d6913e600b60178012803f007c0144023804e49ac3ad887e803f00040078f09005a008c019803b077a126c00f8591209e150429f90590cae014200fc023004e00040078f0900760ef424d818d003e164482785410d2e176c0858520807700cc0118001001e3c2400f85911d62413c6b490590ca6195c82a810b22e500ce011800102464514017c8a3004d00b6000800d1f9a00040078f09004e00bc2c8904f10ae00cc1de816509361d6c29f905900c6194c32b80af20aa00b408590b8806700047e9402f8002048c7e94027801e00040358005004e00bc019904f0c1e1ad401e803b1fa6007c197897b1cae1024217805d080500ee01e800f00d600140008033209e1ad442b802f004e048c01d403d801e01ac0028028806700bc000800f00d600147848027113500be000800f00d600140b74027801e01ac0028001001a009c8278033005e457c328865720aa012c82c4033801e01ac0028001004e413c3078389251605d40b4402f8002003c0358005004e413c3078463001e01ac0028001004e413c82a89f30ca235a48aa801f1d65009e000800f00d6001478483e7004a4154329865120b200bc0199155004e3f5a019c001001e001478484330c1a0f9c012864f114a0584479402f801e01ac002800107ce009482a800d22963f348af84b5137a2292013c985246a4e82007c00f005e))) (q (ReplayFast.packedGroup 4 0x47c005835a801300340074003803e0014001800917f61764683811f117a0a8c1e88c7f01020d82004c0010012047c1ad400b880a003a004c0210015000e00f8005004e001c00480010006006400a83b70046004c03280171b7a00dc0a44017879600d2009c021070a00640018015076e008c00980011b260f2c76f40158032000c0108015000200841c2800f131a39e200ac0150002243c00b8225083a08f432083910ff61dcc40b8071006e28bc217866908cd005e00a82251241000e0768021070a000c009c98d001d000e01b80130002008479585b5000607c42eb8d07023e22f42ef8017004a09dc5c48cc9028202fa009c0010042006408f81130b7e288c217801b002a03e446d820b1ca1002600f8005004e001c00a8001003a07c40e7801901da4ec40198039001200b41c28cb9047a085401a80bf00361f1c1e5898d0ffe00bc01883928013000400c801d039e07c49d8803303da002465c80bf01fe004a004c02b001200d41de861707f900e6010802b00121e04016803510820ef4287403380024ec408f835b02420a32016c01500561e0c3c0803500361d6c66e8214803b341c0e38a7b002500260008a3125fe245c522878e800f007c002802d0066001c000801d023e4ec453d828d06b6042409081c4800f001400f8033005a) (q (ReplayFast.packedGroup 1 0x63400f8005004e001c00180010056006407680090016006c1df80a11dcd002e00080190056002408f800b025a10cc00d800101421d72005c0010012) (ReplayFast.packedGroup 0 0x290022000c00080788007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36125 : (runProg 6 (evenMask 217) (s36125,get4 s36125 0) p36125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h53 h54 h74 h75 h85 h89 h98 h115 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36125 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7265 u74 74),(R u65 Z19 65)⟩,⟨Z1029,Z5154,Z7831,Z1029⟩,⟨Z1919,Z5848,Z1919,Z1919⟩,⟨Z2674,Z6811,Z2674,Z2674⟩⟩,⟨⟨Z285,Z3855,(R (R Z7368 u11 11) u75 75),Z285⟩,⟨(R u96 Z1245 96),Z5377,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6116,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,(R (R Z6931 u11 11) u75 75),Z2988,Z2988⟩⟩,⟨⟨(R u9 Z465 9),Z4536,Z7500,(R u9 Z465 9)⟩,⟨(R u89 Z1505 89),Z5487,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2273 112),(R Z6364 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3147,(R Z7050 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4906,(R (R Z7649 u85 85) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5702,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6713,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,Z7156,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R (R Z7294 u11 11) u75 75),(R u65 Z130 65)⟩,⟨(R u54 Z1102 54),Z5188,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z1959,Z5869,Z1959,Z1959⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6849,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z308,Z3874,(R (R Z7397 u11 11) u75 75),Z308⟩,⟨(R u89 Z1340 89),Z5405,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6164,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3020 u51 51),Z6952,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z618,Z4741,Z7533,Z618⟩,⟨(R u96 Z1548 96),Z5516,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z6441,Z2314,Z2314⟩,⟨(R Z3206 u118 118),(R Z7070 u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z926,Z4984,(R Z7672 u85 85),Z926⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5743,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R Z6738 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,(R (R (R Z7187 u11 11) u74 74) u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z181,Z3761,(R (R Z7314 u11 11) u75 75),Z181⟩,⟨Z1151,Z5274,Z1151,Z1151⟩,⟨Z2007,Z5979,Z2007,Z2007⟩,⟨Z2840,Z6887,Z2840,Z2840⟩⟩,⟨⟨Z344,Z4016,(R Z7431 u85 85),Z344⟩,⟨(R u89 Z1401 89),Z5430,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R (R Z6245 u11 11) u75 75) u85 85),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3067,(R Z6981 u85 85),Z3067,Z3067⟩⟩,⟨⟨(R Z665 u73 73),Z4784,(R Z7570 u85 85),(R Z665 u73 73)⟩,⟨(R u32 Z1581 32),Z5603,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2339,(R Z6544 u98 98),Z2339,Z2339⟩,⟨Z3264,Z7099,Z3264,Z3264⟩⟩,⟨⟨Z970,Z5080,(R Z7748 u98 98),Z970⟩,⟨Z1824,Z5770,Z1824,Z1824⟩,⟨(R u112 Z2482 112),(R Z6761 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3519,(R Z7209 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,(R (R (R Z7336 u11 11) u75 75) u85 85),(R u65 Z233 65)⟩,⟨(R u32 Z1206 32),Z5335,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z6052,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2952,(R Z6910 u74 74),Z2952,Z2952⟩⟩,⟨⟨Z380,Z4320,Z7468,Z380⟩,⟨(R u96 Z1451 96),Z5459,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u75 75),(R (R Z6285 u11 11) u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3108,Z7019,Z3108,Z3108⟩⟩,⟨⟨(R Z719 u74 74),Z4848,Z7605,(R Z719 u74 74)⟩,⟨(R u32 Z1631 32),Z5638,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2363 48),Z6604,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,(R Z7131 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z1004,Z5118,Z7795,Z1004⟩,⟨(R Z1868 u98 98),Z5807,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2646,(R Z6783 u98 98),Z2646,Z2646⟩,⟨Z3591,(R (R Z7232 u74 74) u85 85),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7271 u74 74),(R u65 Z27 65)⟩,⟨Z1036,Z5160,Z1036,Z1036⟩,⟨Z1924,Z5853,Z1924,Z1924⟩,⟨(R Z2678 u115 115),(R Z6822 u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z289,Z3860,(R (R Z7374 u11 11) u75 75),Z289⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5383,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,(R Z6121 u85 85),Z2083,Z2083⟩,⟨Z2992,(R Z6936 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z472,Z4576,(R Z7505 u85 85),Z472⟩,⟨(R u32 Z1520 32),Z5495,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z6376,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3154 u121 121),(R (R Z7055 u11 11) u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4923,(R Z7653 u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5707,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),Z6718,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,Z7172,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3704,(R (R Z7299 u11 11) u75 75),Z159⟩,⟨(R u54 Z1113 54),Z5213,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1974 u118 118),(R Z5914 u98 98),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 Z2821 119),Z6856,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3878,Z7404,(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1359 u74 74),Z5413,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2144,(R Z6184 u74 74),Z2144,Z2144⟩,⟨Z3031,(R Z6961 u98 98),Z3031,Z3031⟩⟩,⟨⟨(R u9 Z624 9),Z4755,Z7540,(R u9 Z624 9)⟩,⟨(R u96 Z1558 96),Z5547,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,(R Z6460 u85 85),Z2326,Z2326⟩,⟨Z3211,Z7076,Z3211,Z3211⟩⟩,⟨⟨(R Z931 u81 81),Z5022,(R Z7686 u85 85),(R Z931 u81 81)⟩,⟨Z1800,Z5747,Z1800,Z1800⟩,⟨(R u48 Z2465 48),Z6742,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3493,(R (R Z7192 u74 74) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z186,Z3765,(R (R (R Z7320 u11 11) u75 75) u85 85),Z186⟩,⟨(R Z1172 u55 55),Z5305,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2014,Z5996,Z2014,Z2014⟩,⟨(R u119 Z2872 119),Z6893,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z349,Z4096,(R Z7445 u98 98),Z349⟩,⟨(R u32 Z1424 32),Z5436,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2192,(R (R (R Z6256 u11 11) u75 75) u98 98),Z2192,Z2192⟩,⟨Z3078,(R Z6995 u98 98),Z3078,Z3078⟩⟩,⟨⟨(R Z670 u73 73),Z4794,(R Z7577 u85 85),(R Z670 u73 73)⟩,⟨(R u96 Z1601 96),Z5617,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2343,(R Z6560 u98 98),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7106,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5093,(R Z7766 u98 98),(R (R Z985 u81 81) u115 115)⟩,⟨Z1833,Z5779,Z1833,Z1833⟩,⟨(R u112 Z2487 112),(R (R Z6765 u11 11) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3525,(R (R Z7215 u74 74) u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z262,Z3827,(R (R (R Z7342 u11 11) u75 75) u85 85),Z262⟩,⟨(R u32 Z1215 32),Z5353,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),(R Z6064 u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R Z6916 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z386,Z4348,Z7476,Z386⟩,⟨Z1474,Z5471,Z1474,Z1474⟩,⟨(R Z2241 u75 75),(R Z6304 u85 85),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3115,Z7026,Z3115,Z3115⟩⟩,⟨⟨Z739,Z4860,Z7611,Z739⟩,⟨(R u96 Z1645 96),Z5649,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6628,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,Z7137,Z3352,Z3352⟩⟩,⟨⟨Z1015,Z5126,Z7801,Z1015⟩,⟨Z1873,Z5812,Z1873,Z1873⟩,⟨(R (R Z2650 u50 50) u51 51),Z6792,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3614,(R (R Z7248 u74 74) u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3660,(R Z7277 u74 74),(R u65 Z64 65)⟩,⟨Z1044,Z5173,Z1044,Z1044⟩,⟨(R u54 Z1930 54),Z5860,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2724 113),(R Z6828 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z293,Z3864,(R (R Z7380 u11 11) u75 75),Z293⟩,⟨Z1327,Z5389,Z1327,Z1327⟩,⟨(R u9 Z2093 9),Z6134,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2996 u121 121),Z6943,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z590 u11 11),Z4620,(R Z7522 u98 98),(R Z590 u11 11)⟩,⟨(R u32 Z1530 32),Z5501,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z6396,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u54 Z3163 54),(R (R Z7060 u11 11) u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4938,(R Z7660 u85 85),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5720,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6723,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,(R (R (R (R Z7176 u11 11) u74 74) u75 75) u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3716,(R (R Z7305 u11 11) u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1142 u85 85),Z5260,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1988,Z5960,Z1988,Z1988⟩,⟨(R u119 Z2828 119),Z6867,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z330,Z3883,(R Z7411 u85 85),Z330⟩,⟨(R (R Z1381 u11 11) u25 25),Z5417,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2151,(R Z6212 u74 74),Z2151,Z2151⟩,⟨(R (R Z3046 u115 115) u121 121),Z6965,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u9 Z631 9),Z4761,Z7546,(R u9 Z631 9)⟩,⟨Z1572,Z5571,Z1572,Z1572⟩,⟨Z2330,(R Z6484 u85 85),Z2330,Z2330⟩,⟨(R Z3235 u55 55),Z7086,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z936,Z5053,(R Z7735 u98 98),Z936⟩,⟨(R Z1814 u115 115),Z5751,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2474 112),(R Z6750 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,(R Z7199 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z190,Z3773,(R (R Z7325 u11 11) u75 75),Z190⟩,⟨(R u119 Z1184 119),Z5309,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2018,Z6020,Z2018,Z2018⟩,⟨(R u49 Z2895 49),(R (R (R Z6901 u11 11) u74 74) u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z353,Z4164,(R Z7452 u98 98),Z353⟩,⟨(R u32 Z1431 32),Z5442,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2212 u11 11),(R (R Z6264 u11 11) u75 75),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3093,Z7006,Z3093,Z3093⟩⟩,⟨⟨Z678,Z4805,(R Z7591 u98 98),Z678⟩,⟨(R u96 Z1605 96),Z5621,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z6573,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7111 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z990,Z5097,Z7770,Z990⟩,⟨Z1850,Z5785,Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R (R Z6770 u11 11) u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z7220 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3831,(R (R (R Z7356 u11 11) u75 75) u98 98),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z5364,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z6092,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2968 u50 50),(R (R (R Z6920 u11 11) u75 75) u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z403,Z4400,(R Z7489 u85 85),Z403⟩,⟨Z1482,Z5476,Z1482,Z1482⟩,⟨(R u48 Z2249 48),Z6324,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3126 u53 53),(R Z7039 u74 74),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨Z764,Z4872,Z7620,Z764⟩,⟨(R u96 Z1649 96),Z5669,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6648,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3373,Z7143,Z3373,Z3373⟩⟩,⟨⟨Z1019,Z5140,Z7807,Z1019⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5816,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2666,Z6798,Z2666,Z2666⟩,⟨Z3618,(R (R Z7254 u74 74) u98 98),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3666,(R Z7290 u74 74),(R u65 Z117 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5184,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1937,Z5865,Z1937,Z1937⟩,⟨(R u54 Z2754 54),(R Z6845 u98 98),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z297,Z3870,(R (R Z7386 u11 11) u75 75),Z297⟩,⟨Z1333,Z5396,Z1333,Z1333⟩,⟨(R u9 Z2102 9),Z6158,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3005,(R Z6947 u85 85),Z3005,Z3005⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4734,(R Z7528 u98 98),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1534 32),Z5505,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2306,(R Z6404 u85 85),Z2306,Z2306⟩,⟨(R u54 Z3176 54),(R (R Z7066 u11 11) u75 75),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z922,Z4957,(R Z7666 u85 85),Z922⟩,⟨Z1770,Z5733,Z1770,Z1770⟩,⟨(R u112 Z2433 112),(R Z6731 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R (R (R Z7181 u11 11) u74 74) u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z176,Z3756,(R (R (R Z7310 u11 11) u75 75) u98 98),Z176⟩,⟨(R (R Z1146 u85 85) u118 118),Z5265,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z2001 u55 55),Z5969,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6882,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z335,Z3976,Z7421,Z335⟩,⟨(R u89 Z1388 89),Z5423,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2162,(R (R Z6236 u11 11) u75 75),Z2162,Z2162⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6974 u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z648,Z4768,Z7565,Z648⟩,⟨(R u32 Z1577 32),Z5586,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2335,(R Z6534 u98 98),Z2335,Z2335⟩,⟨(R u119 Z3252 119),Z7093,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5071,(R Z7742 u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z5758,Z1819,Z1819⟩,⟨(R u112 Z2478 112),(R Z6755 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3510,(R (R Z7205 u74 74) u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R (R Z7331 u11 11) u75 75),(R u65 Z221 65)⟩,⟨(R u119 Z1194 119),Z5318,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2022 119),(R (R Z6040 u11 11) u75 75),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u49 Z2907 49),(R (R Z6905 u74 74) u85 85),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z374,Z4276,Z7458,Z374⟩,⟨(R u96 Z1444 96),Z5455,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,(R (R Z6270 u11 11) u75 75),Z2226,Z2226⟩,⟨Z3103,Z7010,Z3103,Z3103⟩⟩,⟨⟨Z697,Z4829,Z7598,Z697⟩,⟨Z1624,Z5627,Z1624,Z1624⟩,⟨(R u48 Z2359 48),Z6592,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3326,(R Z7117 u85 85),Z3326,Z3326⟩⟩,⟨⟨Z999,Z5103,Z7779,Z999⟩,⟨Z1863,Z5797,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R (R Z6776 u11 11) u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3575,(R (R (R Z7228 u74 74) u85 85) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z281,Z3848,(R (R Z7362 u11 11) u75 75),Z281⟩,⟨(R u96 Z1238 96),Z5372,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R Z6104 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,(R (R Z6925 u11 11) u75 75),Z2984,Z2984⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4452,Z7494,(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1498 89),Z5480,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2259 48),Z6352,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3134,(R Z7044 u74 74),Z3134,Z3134⟩⟩,⟨⟨(R Z775 u75 75),Z4897,Z7632,(R Z775 u75 75)⟩,⟨(R u96 Z1653 96),Z5692,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨Z3384,Z7149,Z3384,Z3384⟩⟩,⟨⟨Z1024,Z5145,Z7820,Z1024⟩,⟨Z1905,Z5834,Z1905,Z1905⟩,⟨Z2670,Z6805,Z2670,Z2670⟩,⟨Z3633,(R Z7258 u74 74),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7266 u74 74),(R u65 Z20 65)⟩,⟨Z1030,Z5157,Z7832,Z1030⟩,⟨Z1920,Z5849,Z1920,Z1920⟩,⟨(R Z2675 u115 115),Z6816,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z286,Z3856,(R (R Z7369 u11 11) u75 75),Z286⟩,⟨(R u96 Z1247 96),Z5380,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6117,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2989,Z6932,Z2989,Z2989⟩⟩,⟨⟨(R u9 Z466 9),Z4556,(R (R Z7502 u85 85) u98 98),(R u9 Z466 9)⟩,⟨Z1508,Z5489,Z1508,Z1508⟩,⟨(R u112 Z2274 112),Z6365,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3151,(R Z7052 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4910,(R (R Z7650 u85 85) u98 98),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5703,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),(R Z6714 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,Z7157,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3688,(R (R (R Z7295 u11 11) u75 75) u85 85),(R Z139 u75 75)⟩,⟨(R u54 Z1104 54),Z5189,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5870,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u119 Z2815 119),Z6853,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z309,Z3875,(R Z7399 u85 85),Z309⟩,⟨(R u89 Z1342 89),Z5409,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6168,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3021 u51 51),Z6957,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u9 Z619 9),Z4743,Z7537,(R u9 Z619 9)⟩,⟨(R u96 Z1549 96),Z5520,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z6443,Z2315,Z2315⟩,⟨Z3207,(R Z7072 u98 98),Z3207,Z3207⟩⟩,⟨⟨Z927,Z5001,(R Z7675 u85 85),Z927⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5744,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2460 48),Z6739,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3488,(R Z7188 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z182,Z3762,(R (R Z7317 u11 11) u75 75),Z182⟩,⟨Z1159,Z5287,Z1159,Z1159⟩,⟨(R u119 Z2009 119),Z5980,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u54 Z2852 54),(R Z6889 u85 85),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z345,Z4024,(R Z7432 u85 85),Z345⟩,⟨(R Z1411 u75 75),Z5432,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2185 u74 74),(R (R (R Z6246 u11 11) u75 75) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3073,(R Z6992 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R Z666 u73 73),Z4785,(R Z7571 u85 85),(R Z666 u73 73)⟩,⟨(R u32 Z1582 32),Z5607,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2340,(R Z6546 u98 98),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7100,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z979,Z5083,(R Z7751 u98 98),Z979⟩,⟨Z1826,Z5772,Z1826,Z1826⟩,⟨(R u112 Z2483 112),(R Z6762 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3521,(R Z7212 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3817,(R (R (R Z7337 u11 11) u75 75) u85 85),(R u65 Z238 65)⟩,⟨(R u32 Z1209 32),Z5336,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),(R Z6056 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2953,(R Z6911 u74 74),Z2953,Z2953⟩⟩,⟨⟨Z382,Z4332,Z7471,Z382⟩,⟨(R u96 Z1452 96),Z5464,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u75 75),(R (R Z6288 u11 11) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3109,Z7020,Z3109,Z3109⟩⟩,⟨⟨(R Z720 u74 74),Z4850,Z7606,(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),Z5642,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6608,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R Z7134 u98 98),Z3337,Z3337⟩⟩,⟨⟨Z1005,Z5119,Z7796,Z1005⟩,⟨Z1869,Z5808,Z1869,Z1869⟩,⟨Z2647,Z6784,Z2647,Z2647⟩,⟨Z3594,(R (R Z7235 u74 74) u85 85),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7272 u74 74),(R u65 Z30 65)⟩,⟨Z1037,Z5164,Z1037,Z1037⟩,⟨Z1925,Z5857,Z1925,Z1925⟩,⟨(R Z2679 u115 115),(R Z6823 u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z290,Z3861,(R (R Z7375 u11 11) u75 75),Z290⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5385,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2084,(R Z6123 u85 85),Z2084,Z2084⟩,⟨(R Z2993 u121 121),Z6937,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z475,Z4588,(R Z7506 u85 85),Z475⟩,⟨(R u32 Z1521 32),Z5497,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z6377,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3156 u121 121),(R (R (R Z7056 u11 11) u75 75) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4926,(R Z7657 u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5712,Z1723,Z1723⟩,⟨(R u48 Z2410 48),(R Z6719 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3436,(R (R (R Z7173 u11 11) u74 74) u75 75),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z160,Z3708,(R (R Z7300 u11 11) u75 75),Z160⟩,⟨(R u54 Z1114 54),Z5225,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5922,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u119 Z2822 119),Z6857,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3880,Z7405,(R (R Z323 u3 3) u5 5)⟩,⟨Z1360,Z5414,Z1360,Z1360⟩,⟨Z2145,(R (R Z6188 u74 74) u85 85),Z2145,Z2145⟩,⟨Z3032,Z6962,Z3032,Z3032⟩⟩,⟨⟨(R u9 Z625 9),Z4757,Z7543,(R u9 Z625 9)⟩,⟨(R u96 Z1559 96),Z5548,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,(R Z6467 u85 85),Z2327,Z2327⟩,⟨Z3223,Z7079,Z3223,Z3223⟩⟩,⟨⟨(R Z932 u81 81),Z5025,(R Z7687 u85 85),(R Z932 u81 81)⟩,⟨Z1809,Z5748,Z1809,Z1809⟩,⟨(R u48 Z2471 48),Z6745,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,(R Z7193 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z187,Z3767,(R (R (R Z7322 u11 11) u75 75) u98 98),Z187⟩,⟨(R Z1173 u55 55),Z5306,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2015 119),Z6000,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2873 119),Z6894,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z350,Z4128,(R Z7446 u98 98),Z350⟩,⟨(R u32 Z1425 32),Z5437,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2200,(R (R Z6258 u11 11) u75 75),Z2200,Z2200⟩,⟨Z3080,(R Z6998 u98 98),Z3080,Z3080⟩⟩,⟨⟨Z671,Z4802,(R Z7588 u98 98),Z671⟩,⟨(R u96 Z1602 96),Z5618,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2344,(R Z6564 u98 98),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7108 u85 85) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5094,(R Z7767 u98 98),(R (R Z986 u81 81) u115 115)⟩,⟨Z1834,Z5780,Z1834,Z1834⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R Z6766 u11 11) u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3536,(R (R Z7217 u74 74) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z263,Z3828,(R (R (R Z7353 u11 11) u75 75) u98 98),Z263⟩,⟨(R u32 Z1218 32),Z5359,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z6068,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R (R Z6917 u11 11) u75 75),Z2962,Z2962⟩⟩,⟨⟨Z391,Z4352,Z7478,Z391⟩,⟨Z1475,Z5472,Z1475,Z1475⟩,⟨(R u48 Z2243 48),(R Z6310 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3117,Z7035,Z3117,Z3117⟩⟩,⟨⟨Z740,Z4865,Z7612,Z740⟩,⟨(R u96 Z1646 96),Z5652,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6630,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,Z7138,Z3357,Z3357⟩⟩,⟨⟨Z1016,Z5127,Z7802,Z1016⟩,⟨(R (R Z1892 u33 33) u53 53),Z5813,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6793,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3615,(R (R Z7249 u74 74) u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3661,(R Z7280 u74 74),(R u65 Z67 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5178,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1931,Z5862,Z1931,Z1931⟩,⟨(R u54 Z2748 54),(R Z6840 u98 98),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z294,Z3866,(R (R Z7381 u11 11) u75 75),Z294⟩,⟨(R Z1328 u25 25),Z5390,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2095,Z6142,Z2095,Z2095⟩,⟨(R Z2997 u121 121),Z6944,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z591,Z4716,(R Z7523 u98 98),Z591⟩,⟨(R u32 Z1531 32),Z5502,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z6398,Z2295,Z2295⟩,⟨Z3165,(R (R Z7061 u11 11) u75 75),Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4944,(R Z7661 u85 85),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5723,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6724,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R (R (R (R Z7178 u11 11) u74 74) u75 75) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z173,Z3719,(R (R Z7306 u11 11) u75 75),Z173⟩,⟨(R (R Z1143 u85 85) u118 118),Z5262,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1990,(R Z5964 u74 74),Z1990,Z1990⟩,⟨(R u119 Z2829 119),Z6868,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z331,Z3884,(R Z7413 u98 98),Z331⟩,⟨(R Z1382 u25 25),Z5418,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2153,(R Z6224 u74 74),Z2153,Z2153⟩,⟨(R (R Z3047 u115 115) u121 121),Z6969,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z634,Z4762,Z7549,Z634⟩,⟨(R u32 Z1574 32),Z5581,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,(R Z6488 u85 85),Z2332,Z2332⟩,⟨(R Z3236 u55 55),Z7087,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z941,Z5056,(R Z7738 u98 98),Z941⟩,⟨(R Z1815 u115 115),Z5752,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u112 Z2475 112),(R Z6751 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3501,(R Z7200 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z191,Z3774,(R (R Z7326 u11 11) u75 75),Z191⟩,⟨Z1191,Z5312,Z1191,Z1191⟩,⟨(R u119 Z2019 119),Z6024,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u49 Z2898 49),(R Z6902 u74 74),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z354,Z4204,Z7453,Z354⟩,⟨(R u32 Z1432 32),Z5443,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,(R (R Z6265 u11 11) u75 75),Z2217,Z2217⟩,⟨Z3099,Z7007,Z3099,Z3099⟩⟩,⟨⟨Z679,Z4808,(R Z7594 u98 98),Z679⟩,⟨(R u96 Z1606 96),Z5624,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z6575,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3318,(R Z7112 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z991,Z5098,Z7773,Z991⟩,⟨Z1851,Z5786,Z1851,Z1851⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R Z6771 u11 11) u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,⟨Z3566,(R Z7221 u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3832,(R (R (R Z7359 u11 11) u75 75) u98 98),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),Z5365,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z6096,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2970 u50 50),(R (R (R Z6922 u11 11) u75 75) u98 98),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z404,Z4432,(R Z7491 u98 98),Z404⟩,⟨Z1486,Z5477,Z1486,Z1486⟩,⟨(R u48 Z2253 48),Z6328,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3130 u53 53),(R Z7040 u74 74),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z765,Z4874,Z7621,Z765⟩,⟨(R u96 Z1650 96),Z5670,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6652,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3375,Z7144,Z3375,Z3375⟩⟩,⟨⟨Z1021,Z5142,Z7815,Z1021⟩,⟨Z1899,Z5818,Z1899,Z1899⟩,⟨Z2667,Z6799,Z2667,Z2667⟩,⟨Z3619,(R (R Z7255 u74 74) u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3668,(R Z7291 u74 74),(R u65 Z118 65)⟩,⟨Z1095,Z5185,Z1095,Z1095⟩,⟨Z1942,Z5866,Z1942,Z1942⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R Z6846 u98 98),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z298,Z3871,(R (R Z7387 u11 11) u75 75),Z298⟩,⟨(R u89 Z1335 89),Z5398,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2104 u33 33),Z6160,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3006,(R Z6949 u98 98),Z3006,Z3006⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4736,(R Z7529 u98 98),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1535 32),Z5506,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,(R Z6412 u98 98),Z2311,Z2311⟩,⟨Z3181,(R (R Z7067 u11 11) u75 75),Z3181,Z3181⟩⟩,⟨⟨Z923,Z4959,(R Z7667 u85 85),Z923⟩,⟨(R (R Z1786 u33 33) u51 51),Z5734,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2434 112),(R (R Z6732 u11 11) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3458,(R (R (R Z7182 u11 11) u74 74) u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z177,Z3758,(R (R Z7311 u11 11) u75 75),Z177⟩,⟨(R Z1147 u118 118),Z5266,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2002 u55 55),Z5973,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6883,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z336,Z3984,(R Z7425 u85 85),Z336⟩,⟨(R u89 Z1390 89),Z5424,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2165,(R (R Z6238 u11 11) u75 75),Z2165,Z2165⟩,⟨Z3052,(R Z6975 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z652,Z4773,Z7566,Z652⟩,⟨(R u32 Z1578 32),Z5597,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,(R Z6535 u98 98),Z2336,Z2336⟩,⟨(R u119 Z3254 119),Z7094,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5072,(R Z7745 u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z5759,Z1820,Z1820⟩,⟨(R u112 Z2479 112),(R Z6756 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3514,(R Z7206 u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3800,(R (R (R (R Z7333 u11 11) u75 75) u85 85) u98 98),(R u65 Z225 65)⟩,⟨(R Z1195 u85 85),Z5319,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2023 119),Z6042,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u49 Z2910 49),(R (R Z6907 u74 74) u98 98),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z377,Z4280,Z7459,Z377⟩,⟨(R u96 Z1445 96),Z5456,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,(R (R Z6272 u11 11) u75 75),Z2227,Z2227⟩,⟨Z3104,Z7013,Z3104,Z3104⟩⟩,⟨⟨Z705,Z4830,Z7599,Z705⟩,⟨(R u32 Z1627 32),Z5631,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),Z6596,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R Z7128 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z1001,Z5104,Z7781,Z1001⟩,⟨(R Z1865 u98 98),Z5800,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R Z6777 u11 11) u75 75),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3579,(R (R Z7229 u74 74) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z282,Z3849,(R (R Z7363 u11 11) u75 75),Z282⟩,⟨(R u96 Z1241 96),Z5373,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R (R Z6106 u11 11) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R (R Z6926 u11 11) u75 75),Z2985,Z2985⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4468,Z7495,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 Z1499 89),Z5481,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2260 48),(R Z6353 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3139,(R Z7045 u74 74),Z3139,Z3139⟩⟩,⟨⟨Z777,Z4899,(R (R Z7643 u85 85) u98 98),Z777⟩,⟨(R u96 Z1654 96),Z5694,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6704,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,Z7151,Z3385,Z3385⟩⟩,⟨⟨Z1025,Z5146,Z7821,Z1025⟩,⟨Z1907,Z5837,Z1907,Z1907⟩,⟨Z2671,(R Z6806 u85 85),Z2671,Z2671⟩,⟨Z3635,(R Z7259 u74 74),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7269 u74 74),(R u65 Z23 65)⟩,⟨Z1031,Z5158,Z7852,Z1031⟩,⟨Z1922,Z5850,Z1922,Z1922⟩,⟨(R Z2676 u115 115),(R Z6820 u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z287,Z3858,(R (R Z7370 u11 11) u75 75),Z287⟩,⟨(R u89 Z1281 89),Z5381,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2076 112),Z6119,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2990,Z6933,Z2990,Z2990⟩⟩,⟨⟨(R u9 Z469 9),Z4564,(R Z7503 u85 85),(R u9 Z469 9)⟩,⟨(R u89 Z1511 89),Z5493,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2275 112),Z6368,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3152 u121 121),(R (R Z7053 u11 11) u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4911,(R (R Z7651 u85 85) u98 98),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5704,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2407 48),(R (R Z6715 u11 11) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,Z7170,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R (R (R Z7297 u11 11) u75 75) u98 98),Z141⟩,⟨(R u54 Z1105 54),Z5192,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R Z1972 u98 98),Z5871,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u119 Z2816 119),Z6854,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z310,Z3876,(R Z7401 u98 98),Z310⟩,⟨Z1348,Z5410,Z1348,Z1348⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R (R Z6170 u11 11) u74 74) u75 75),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3023 u51 51),Z6958,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z621,Z4752,Z7538,Z621⟩,⟨(R u96 Z1556 96),Z5537,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2318,Z6444,Z2318,Z2318⟩,⟨(R Z3208 u118 118),Z7073,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z929,Z5007,(R Z7677 u85 85),Z929⟩,⟨Z1796,Z5745,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z6740,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3489,(R Z7189 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z183,Z3763,(R (R Z7318 u11 11) u75 75),Z183⟩,⟨Z1160,Z5303,Z1160,Z1160⟩,⟨Z2010,(R Z5984 u85 85),Z2010,Z2010⟩,⟨(R u54 Z2853 54),(R Z6891 u98 98),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z347,Z4060,(R Z7433 u85 85),Z347⟩,⟨(R u32 Z1419 32),Z5434,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R (R Z6248 u11 11) u75 75) u85 85),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3075,(R Z6993 u98 98),Z3075,Z3075⟩⟩,⟨⟨(R Z667 u73 73),Z4790,(R Z7572 u85 85),(R Z667 u73 73)⟩,⟨(R u96 Z1599 96),Z5608,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2341,(R Z6548 u98 98),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7101,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z983 u81 81),Z5089,(R Z7752 u98 98),(R Z983 u81 81)⟩,⟨Z1828,Z5775,Z1828,Z1828⟩,⟨(R u112 Z2484 112),(R Z6763 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3522,(R Z7213 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z247,Z3823,(R (R (R Z7340 u11 11) u75 75) u85 85),Z247⟩,⟨(R u32 Z1210 32),Z5337,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R Z6062 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2956,(R Z6914 u74 74),Z2956,Z2956⟩⟩,⟨⟨Z383,Z4336,Z7472,Z383⟩,⟨(R u96 Z1457 96),Z5469,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2239 u75 75),(R (R Z6290 u11 11) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3111,Z7021,Z3111,Z3111⟩⟩,⟨⟨(R Z723 u74 74),Z4851,Z7609,(R Z723 u74 74)⟩,⟨(R u96 Z1643 96),Z5645,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6620,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R Z7135 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z1012,Z5120,Z7797,Z1012⟩,⟨(R Z1870 u98 98),Z5809,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2648,Z6786,Z2648,Z2648⟩,⟨Z3595,(R (R Z7236 u74 74) u85 85),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3652,(R Z7275 u74 74),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1040,Z5167,Z1040,Z1040⟩,⟨(R u54 Z1927 54),Z5858,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6826 u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z291,Z3862,(R (R Z7376 u11 11) u75 75),Z291⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5386,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2086,(R Z6130 u98 98),Z2086,Z2086⟩,⟨(R Z2994 u121 121),Z6939,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z478,Z4596,(R Z7509 u85 85),Z478⟩,⟨(R u32 Z1522 32),Z5498,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6380,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3157 u121 121),(R (R (R Z7058 u11 11) u75 75) u98 98),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z883,Z4929,(R Z7658 u85 85),Z883⟩,⟨(R (R Z1733 u33 33) u50 50),Z5717,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6721 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,(R (R (R Z7174 u11 11) u74 74) u75 75),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3710,(R (R Z7301 u11 11) u75 75),Z161⟩,⟨Z1133,Z5230,Z1133,Z1133⟩,⟨(R (R Z1976 u98 98) u118 118),Z5950,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u119 Z2823 119),Z6863,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3881,Z7408,(R (R Z326 u3 3) u5 5)⟩,⟨Z1369,Z5415,Z1369,Z1369⟩,⟨Z2146,(R (R Z6196 u74 74) u98 98),Z2146,Z2146⟩,⟨Z3035,Z6963,Z3035,Z3035⟩⟩,⟨⟨Z628,Z4759,Z7544,Z628⟩,⟨(R u96 Z1560 96),Z5552,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,(R Z6468 u85 85),Z2328,Z2328⟩,⟨(R Z3232 u55 55),Z7081,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z933 u81 81),Z5027,(R Z7733 u98 98),(R Z933 u81 81)⟩,⟨(R Z1812 u115 115),Z5749,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2472 112),(R (R (R Z6748 u11 11) u74 74) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3496,(R Z7195 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z188,Z3769,(R (R Z7323 u11 11) u75 75),Z188⟩,⟨Z1180,Z5307,Z1180,Z1180⟩,⟨Z2016,Z6004,Z2016,Z2016⟩,⟨(R u119 Z2876 119),Z6895,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z351,Z4132,(R Z7447 u98 98),Z351⟩,⟨(R u32 Z1426 32),Z5438,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2201,(R (R Z6260 u11 11) u75 75),Z2201,Z2201⟩,⟨Z3081,Z7001,Z3081,Z3081⟩⟩,⟨⟨Z676,Z4803,(R Z7589 u98 98),Z676⟩,⟨(R u96 Z1603 96),Z5619,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2345,(R Z6568 u98 98),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7109 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5095,(R Z7768 u98 98),(R (R Z988 u81 81) u115 115)⟩,⟨Z1843,Z5783,Z1843,Z1843⟩,⟨(R u113 Z2507 113),(R (R (R Z6767 u11 11) u75 75) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,(R Z7218 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z267,Z3829,(R (R (R Z7354 u11 11) u75 75) u98 98),Z267⟩,⟨(R u32 Z1219 32),Z5360,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z6078,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,(R (R Z6918 u11 11) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z392,Z4368,Z7486,Z392⟩,⟨Z1476,Z5473,Z1476,Z1476⟩,⟨(R u48 Z2247 48),(R Z6312 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3118,(R (R (R Z7037 u11 11) u74 74) u75 75),Z3118,Z3118⟩⟩,⟨⟨(R Z747 u11 11),Z4867,Z7615,(R Z747 u11 11)⟩,⟨(R u96 Z1647 96),Z5658,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6632,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩,⟨⟨Z1017,Z5137,Z7805,Z1017⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5814,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6796 u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3616,(R (R Z7250 u74 74) u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3663,(R Z7281 u74 74),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5179,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u54 Z1932 54),Z5863,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 Z2749 54),(R Z6841 u98 98),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z295,Z3868,(R (R Z7382 u11 11) u75 75),Z295⟩,⟨(R Z1329 u25 25),Z5391,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u9 Z2096 9),Z6143,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2999,Z6945,Z2999,Z2999⟩⟩,⟨⟨Z611,Z4720,(R Z7524 u98 98),Z611⟩,⟨(R u32 Z1532 32),Z5503,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2300,Z6400,Z2300,Z2300⟩,⟨(R u54 Z3166 54),(R (R Z7062 u11 11) u75 75),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4953,(R Z7664 u85 85),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5725,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6725,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,(R (R (R Z7179 u11 11) u74 74) u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z174,Z3724,(R (R Z7307 u11 11) u75 75),Z174⟩,⟨(R (R Z1144 u85 85) u118 118),Z5263,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1992,(R (R Z5966 u11 11) u75 75),Z1992,Z1992⟩,⟨(R u119 Z2833 119),Z6871,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z332,Z3885,Z7414,Z332⟩,⟨(R (R Z1383 u11 11) u25 25),Z5420,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2156,(R Z6228 u74 74),Z2156,Z2156⟩,⟨(R Z3048 u121 121),(R (R Z6972 u85 85) u98 98),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z4763,Z7551,(R u9 Z637 9)⟩,⟨(R u32 Z1575 32),Z5582,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,(R Z6492 u85 85),Z2333,Z2333⟩,⟨(R u119 Z3248 119),Z7088,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5062,(R Z7740 u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1817 u115 115),Z5755,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2476 112),(R (R Z6752 u74 74) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3505,(R Z7201 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z192,Z3793,(R (R Z7329 u11 11) u75 75),Z192⟩,⟨(R u119 Z1192 119),Z5313,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2020 119),(R Z6036 u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u49 Z2901 49),(R Z6903 u74 74),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z365,Z4256,Z7454,Z365⟩,⟨Z1437,Z5446,Z1437,Z1437⟩,⟨Z2218,(R (R Z6266 u11 11) u75 75),Z2218,Z2218⟩,⟨Z3100,Z7008,Z3100,Z3100⟩⟩,⟨⟨Z694,Z4812,(R Z7595 u98 98),Z694⟩,⟨(R u96 Z1607 96),Z5625,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6576,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,(R Z7115 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z992,Z5100,Z7775,Z992⟩,⟨Z1852,Z5787,Z1852,Z1852⟩,⟨(R u113 Z2550 113),(R (R Z6772 u11 11) u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3569,(R Z7224 u74 74),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z276,Z3842,(R (R (R Z7360 u11 11) u75 75) u98 98),Z276⟩,⟨(R u96 Z1235 96),Z5368,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z6100,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2971 u50 50),(R (R Z6923 u11 11) u75 75),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z405,Z4436,Z7492,Z405⟩,⟨(R Z1489 u25 25),Z5478,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2254 48),Z6344,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3131 u53 53),(R (R Z7041 u74 74) u85 85),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R Z773 u75 75),Z4875,Z7630,(R Z773 u75 75)⟩,⟨(R u96 Z1651 96),Z5671,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6664,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3378,Z7145,Z3378,Z3378⟩⟩,⟨⟨Z1022,Z5143,Z7816,Z1022⟩,⟨Z1900,Z5822,Z1900,Z1900⟩,⟨Z2668,Z6800,Z2668,Z2668⟩,⟨Z3620,(R (R Z7256 u74 74) u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3670,(R Z7292 u74 74),(R u65 Z126 65)⟩,⟨(R u54 Z1099 54),Z5186,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R u54 Z1943 54),Z5867,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z6847 u98 98),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z299,Z3872,(R (R Z7395 u11 11) u75 75),Z299⟩,⟨(R u89 Z1337 89),Z5401,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2110,Z6161,Z2110,Z2110⟩,⟨Z3009,Z6950,Z3009,Z3009⟩⟩,⟨⟨(R Z616 u75 75),Z4737,(R Z7530 u98 98),(R Z616 u75 75)⟩,⟨(R u96 Z1546 96),Z5508,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z6428,Z2312,Z2312⟩,⟨Z3190,Z7068,Z3190,Z3190⟩⟩,⟨⟨Z924,Z4969,(R Z7670 u85 85),Z924⟩,⟨(R (R Z1787 u3 3) u33 33),Z5738,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2435 112),Z6733,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,(R (R (R Z7185 u11 11) u74 74) u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z179,Z3759,(R (R Z7312 u11 11) u75 75),Z179⟩,⟨Z1148,Z5267,Z1148,Z1148⟩,⟨Z2004,Z5976,Z2004,Z2004⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6884 u74 74),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z342,Z3988,(R Z7427 u85 85),Z342⟩,⟨(R u89 Z1397 89),Z5427,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2168,(R (R Z6240 u11 11) u75 75),Z2168,Z2168⟩,⟨Z3054,(R Z6976 u85 85),Z3054,Z3054⟩⟩,⟨⟨Z654,Z4774,(R (R Z7568 u85 85) u98 98),Z654⟩,⟨(R u32 Z1579 32),Z5599,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2337,(R Z6536 u98 98),Z2337,Z2337⟩,⟨(R u119 Z3255 119),(R Z7095 u85 85),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z967,Z5073,(R Z7746 u98 98),Z967⟩,⟨Z1821,Z5760,Z1821,Z1821⟩,⟨(R u112 Z2480 112),(R Z6757 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3515,(R Z7207 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3810,(R (R (R Z7334 u11 11) u75 75) u85 85),(R u65 Z227 65)⟩,⟨Z1201,Z5322,Z1201,Z1201⟩,⟨Z2025,Z6045,Z2025,Z2025⟩,⟨Z2946,(R Z6908 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z378,Z4288,Z7460,Z378⟩,⟨(R u96 Z1446 96),Z5457,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R (R Z6282 u11 11) u75 75),Z2229,Z2229⟩,⟨Z3105,Z7015,Z3105,Z3105⟩⟩,⟨⟨Z706,Z4833,Z7602,Z706⟩,⟨(R u32 Z1628 32),Z5633,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),Z6600,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,(R Z7129 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z1002,Z5106,Z7786,Z1002⟩,⟨(R Z1866 u98 98),Z5801,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2628,(R (R Z6778 u11 11) u75 75),Z2628,Z2628⟩,⟨Z3586,(R (R Z7230 u74 74) u85 85),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z283,Z3852,(R (R Z7364 u11 11) u75 75),Z283⟩,⟨(R u96 Z1242 96),Z5374,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R (R Z6108 u11 11) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2986,(R (R Z6929 u11 11) u75 75),Z2986,Z2986⟩⟩,⟨⟨(R u9 Z460 9),Z4512,Z7498,(R u9 Z460 9)⟩,⟨Z1502,Z5482,Z1502,Z1502⟩,⟨(R u48 Z2261 48),(R Z6356 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,(R Z7046 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4900,(R (R Z7644 u85 85) u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5697,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z6708,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,Z7152,Z3393,Z3393⟩⟩,⟨⟨Z1027,Z5147,Z7822,Z1027⟩,⟨Z1912,Z5845,Z1912,Z1912⟩,⟨Z2672,(R Z6808 u98 98),Z2672,Z2672⟩,⟨Z3637,(R Z7262 u74 74),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R Z7270 u74 74),(R u65 Z24 65)⟩,⟨Z1034,Z5159,Z1034,Z1034⟩,⟨Z1923,Z5852,Z1923,Z1923⟩,⟨(R Z2677 u115 115),(R Z6821 u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z288,Z3859,(R (R Z7371 u11 11) u75 75),Z288⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5382,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2079,Z6120,Z2079,Z2079⟩,⟨Z2991,(R Z6934 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z471,Z4568,(R Z7504 u85 85),Z471⟩,⟨(R Z1516 u85 85),Z5494,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2279 112),Z6372,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3153 u121 121),(R (R Z7054 u11 11) u75 75),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4916,(R Z7652 u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5706,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),Z6716,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3433,Z7171,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3703,(R (R Z7298 u11 11) u75 75),Z158⟩,⟨(R u54 Z1108 54),Z5193,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5872,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u119 Z2817 119),Z6855,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z320,Z3877,Z7402,Z320⟩,⟨Z1351,Z5411,Z1351,Z1351⟩,⟨Z2136,(R (R (R Z6172 u11 11) u74 74) u75 75),Z2136,Z2136⟩,⟨(R Z3025 u51 51),(R Z6959 u85 85),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z622,Z4753,Z7539,Z622⟩,⟨(R u96 Z1557 96),Z5543,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2319,(R (R Z6456 u85 85) u98 98),Z2319,Z2319⟩,⟨(R Z3210 u118 118),Z7075,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z930 u81 81),Z5014,(R Z7685 u85 85),(R Z930 u81 81)⟩,⟨Z1798,Z5746,Z1798,Z1798⟩,⟨(R u48 Z2463 48),Z6741,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3491,(R (R Z7190 u74 74) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z185,Z3764,(R (R Z7319 u11 11) u75 75),Z185⟩,⟨Z1165,Z5304,Z1165,Z1165⟩,⟨(R u119 Z2013 119),(R Z5992 u98 98),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2865 u55 55),Z6892,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z348,Z4084,(R Z7444 u98 98),Z348⟩,⟨(R u32 Z1420 32),Z5435,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R (R (R Z6254 u11 11) u75 75) u98 98),Z2189,Z2189⟩,⟨Z3077,(R Z6994 u98 98),Z3077,Z3077⟩⟩,⟨⟨(R Z669 u73 73),Z4791,(R Z7576 u85 85),(R Z669 u73 73)⟩,⟨(R u96 Z1600 96),Z5614,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2342,(R Z6558 u98 98),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7104,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5091,(R Z7753 u98 98),(R (R Z984 u81 81) u115 115)⟩,⟨Z1831,Z5776,Z1831,Z1831⟩,⟨(R u112 Z2485 112),(R (R Z6764 u11 11) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3524,(R Z7214 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z261,Z3826,(R (R (R Z7341 u11 11) u75 75) u85 85),Z261⟩,⟨(R u32 Z1212 32),Z5339,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),(R Z6063 u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R Z6915 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z385,Z4344,Z7473,Z385⟩,⟨Z1466,Z5470,Z1466,Z1466⟩,⟨(R Z2240 u75 75),(R (R Z6292 u11 11) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3112,Z7024,Z3112,Z3112⟩⟩,⟨⟨Z738,Z4854,Z7610,Z738⟩,⟨(R u96 Z1644 96),Z5646,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6624,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,(R Z7136 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z1014,Z5122,Z7800,Z1014⟩,⟨Z1871,Z5811,Z1871,Z1871⟩,⟨(R (R Z2649 u50 50) u51 51),Z6787,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3613,(R (R Z7237 u74 74) u85 85),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3658,(R Z7276 u74 74),(R u65 Z62 65)⟩,⟨Z1041,Z5171,Z1041,Z1041⟩,⟨Z1929,Z5859,Z1929,Z1929⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6827 u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z292,Z3863,(R (R Z7377 u11 11) u75 75),Z292⟩,⟨Z1307,Z5388,Z1307,Z1307⟩,⟨(R u9 Z2090 9),(R Z6132 u98 98),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2995 u121 121),Z6940,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z588 u11 11),Z4604,(R Z7511 u85 85),(R Z588 u11 11)⟩,⟨(R u32 Z1523 32),Z5499,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6392,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,(R (R Z7059 u11 11) u75 75),Z3158,Z3158⟩⟩,⟨⟨Z894,Z4932,(R Z7659 u85 85),Z894⟩,⟨(R (R Z1734 u2 2) u33 33),Z5718,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2428 112),Z6722,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3439,(R (R (R Z7175 u11 11) u74 74) u75 75),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3715,(R (R Z7304 u11 11) u75 75),(R (R Z164 u2 2) u3 3)⟩,⟨Z1138,Z5257,Z1138,Z1138⟩,⟨Z1977,Z5951,Z1977,Z1977⟩,⟨(R u119 Z2827 119),Z6866,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z329,Z3882,Z7409,Z329⟩,⟨Z1378,Z5416,Z1378,Z1378⟩,⟨Z2150,(R Z6208 u74 74),Z2150,Z2150⟩,⟨Z3044,Z6964,Z3044,Z3044⟩⟩,⟨⟨(R u9 Z630 9),Z4760,Z7545,(R u9 Z630 9)⟩,⟨(R u96 Z1561 96),Z5557,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,(R Z6472 u85 85),Z2329,Z2329⟩,⟨Z3234,(R Z7083 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R Z934 u81 81),Z5028,(R Z7734 u98 98),(R Z934 u81 81)⟩,⟨Z1813,Z5750,Z1813,Z1813⟩,⟨(R u112 Z2473 112),(R Z6749 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,(R Z7196 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z189,Z3771,(R (R Z7324 u11 11) u75 75),Z189⟩,⟨(R u119 Z1181 119),Z5308,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2017 119),Z6008,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2892 u118 118),Z6900,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z352,Z4140,(R Z7450 u98 98),Z352⟩,⟨(R u32 Z1430 32),Z5441,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,(R (R Z6262 u11 11) u75 75),Z2203,Z2203⟩,⟨Z3086,Z7002,Z3086,Z3086⟩⟩,⟨⟨Z677,Z4804,(R Z7590 u98 98),Z677⟩,⟨(R u96 Z1604 96),Z5620,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,Z6572,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7110 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z989,Z5096,Z7769,Z989⟩,⟨Z1844,Z5784,Z1844,Z1844⟩,⟨(R u113 Z2509 113),(R (R (R Z6769 u11 11) u75 75) u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3543,(R Z7219 u74 74),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3830,(R (R (R Z7355 u11 11) u75 75) u98 98),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z5362,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z6080,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2967 u50 50),(R (R Z6919 u11 11) u75 75),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z395,Z4384,Z7487,Z395⟩,⟨Z1481,Z5475,Z1481,Z1481⟩,⟨(R u48 Z2248 48),Z6320,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R Z7038 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z748,Z4871,Z7616,Z748⟩,⟨(R u96 Z1648 96),Z5668,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6644,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3372,Z7142,Z3372,Z3372⟩⟩,⟨⟨Z1018,Z5139,Z7806,Z1018⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5815,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2665,Z6797,Z2665,Z2665⟩,⟨Z3617,(R (R Z7251 u74 74) u98 98),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3665,(R Z7282 u74 74),(R u65 Z115 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5183,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u54 Z1934 54),Z5864,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2750 54),(R Z6842 u98 98),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z296,Z3869,(R (R Z7385 u11 11) u75 75),Z296⟩,⟨(R Z1330 u25 25),Z5392,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u9 Z2099 9),Z6148,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3000,Z6946,Z3000,Z3000⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4732,(R Z7525 u98 98),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1533 32),Z5504,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2305,(R Z6402 u85 85),Z2305,Z2305⟩,⟨(R u54 Z3167 54),(R (R Z7065 u11 11) u75 75),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z920,Z4956,(R Z7665 u85 85),Z920⟩,⟨Z1765,Z5727,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6728,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,(R (R (R Z7180 u11 11) u74 74) u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z175,Z3735,(R (R (R Z7308 u11 11) u75 75) u85 85),Z175⟩,⟨(R (R Z1145 u85 85) u118 118),Z5264,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1995,(R (R Z5968 u11 11) u75 75),Z1995,Z1995⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6881,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z333,Z3886,Z7417,Z333⟩,⟨(R (R Z1386 u11 11) u25 25),Z5422,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨Z2159,(R (R Z6234 u11 11) u75 75),Z2159,Z2159⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z6973 u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z647,Z4767,Z7564,Z647⟩,⟨(R u32 Z1576 32),Z5583,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,(R Z6533 u98 98),Z2334,Z2334⟩,⟨(R u119 Z3251 119),Z7092,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5068,(R Z7741 u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5757,Z1818,Z1818⟩,⟨(R u112 Z2477 112),(R (R Z6754 u74 74) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3506,(R Z7202 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z193,Z3794,(R (R Z7330 u11 11) u75 75),Z193⟩,⟨(R u119 Z1193 119),Z5316,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2021,(R (R Z6038 u11 11) u75 75),Z2021,Z2021⟩,⟨(R u49 Z2904 49),(R Z6904 u74 74),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z372,Z4264,Z7455,Z372⟩,⟨(R u96 Z1440 96),Z5453,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,(R (R Z6268 u11 11) u75 75),Z2223,Z2223⟩,⟨Z3101,Z7009,Z3101,Z3101⟩⟩,⟨⟨Z695,Z4816,(R Z7596 u98 98),Z695⟩,⟨(R u96 Z1608 96),Z5626,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6580,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,(R Z7116 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z993,Z5101,Z7776,Z993⟩,⟨Z1854,Z5788,Z1854,Z1854⟩,⟨(R u113 Z2552 113),(R (R Z6773 u11 11) u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,(R Z7225 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z277,Z3847,(R (R (R Z7361 u11 11) u75 75) u98 98),Z277⟩,⟨(R u96 Z1236 96),Z5371,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z6102 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2983,(R (R Z6924 u11 11) u75 75),Z2983,Z2983⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4444,Z7493,(R u9 (R u1 Z411 1) 9)⟩,⟨Z1490,Z5479,Z1490,Z1490⟩,⟨(R u48 Z2255 48),Z6349,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3133,(R (R Z7043 u74 74) u98 98),Z3133,Z3133⟩⟩,⟨⟨Z774,Z4878,Z7631,Z774⟩,⟨(R u96 Z1652 96),Z5679,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6668,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3380,Z7146,Z3380,Z3380⟩⟩,⟨⟨Z1023,Z5144,Z7817,Z1023⟩,⟨Z1901,Z5831,Z1901,Z1901⟩,⟨Z2669,Z6803,Z2669,Z2669⟩,⟨Z3632,(R Z7257 u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3684,(R (R Z7293 u11 11) u75 75),(R u65 Z127 65)⟩,⟨Z1101,Z5187,Z1101,Z1101⟩,⟨Z1954,Z5868,Z1954,Z1954⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6848,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z300,Z3873,(R (R Z7396 u11 11) u75 75),Z300⟩,⟨(R u89 Z1338 89),Z5404,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2130 u121 121),Z6163,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3018,Z6951,Z3018,Z3018⟩⟩,⟨⟨(R Z617 u74 74),Z4738,Z7531,(R Z617 u74 74)⟩,⟨(R u96 Z1547 96),Z5512,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z6440,Z2313,Z2313⟩,⟨Z3191,Z7069,Z3191,Z3191⟩⟩,⟨⟨Z925,Z4971,(R Z7671 u85 85),Z925⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5739,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R Z6736 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3464,(R (R (R Z7186 u11 11) u74 74) u75 75),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z180,Z3760,(R (R Z7313 u11 11) u75 75),Z180⟩,⟨Z1149,Z5269,Z1149,Z1149⟩,⟨(R u119 Z2006 119),Z5977,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z6885 u11 11) u75 75),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z343,Z4012,(R Z7428 u85 85),Z343⟩,⟨(R u89 Z1399 89),Z5429,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2183 u98 98),(R (R Z6244 u11 11) u75 75),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3061,(R Z6979 u85 85),Z3061,Z3061⟩⟩,⟨⟨Z660,Z4779,(R Z7569 u85 85),Z660⟩,⟨(R u32 Z1580 32),Z5600,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2338,(R Z6540 u98 98),Z2338,Z2338⟩,⟨Z3260,(R Z7097 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z968,Z5079,(R Z7747 u98 98),Z968⟩,⟨Z1822,Z5768,Z1822,Z1822⟩,⟨(R u112 Z2481 112),(R Z6758 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3517,(R Z7208 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3813,(R (R (R Z7335 u11 11) u75 75) u85 85),(R u65 Z231 65)⟩,⟨(R u32 Z1203 32),Z5330,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z6048,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2949,(R Z6909 u74 74),Z2949,Z2949⟩⟩,⟨⟨Z379,Z4312,Z7465,Z379⟩,⟨(R u96 Z1450 96),Z5458,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R (R Z6284 u11 11) u75 75),Z2236,Z2236⟩,⟨Z3106,Z7016,Z3106,Z3106⟩⟩,⟨⟨Z707,Z4837,Z7603,Z707⟩,⟨(R u32 Z1629 32),Z5637,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),Z6603,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,(R Z7130 u98 98),Z3333,Z3333⟩⟩,⟨⟨Z1003,Z5114,Z7794,Z1003⟩,⟨(R Z1867 u98 98),Z5803,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2645,(R Z6781 u85 85),Z2645,Z2645⟩,⟨Z3589,(R (R Z7231 u74 74) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z284,Z3854,(R (R Z7367 u11 11) u75 75),Z284⟩,⟨(R u96 Z1244 96),Z5376,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6114,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2987,(R (R Z6930 u11 11) u75 75),Z2987,Z2987⟩⟩,⟨⟨(R u9 Z463 9),Z4532,Z7499,(R u9 Z463 9)⟩,⟨(R u89 Z1504 89),Z5483,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2269 112),(R Z6362 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3146,(R Z7047 u74 74),Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4903,(R (R Z7645 u85 85) u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5698,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6712,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,Z7155,Z3394,Z3394⟩⟩,⟨⟨Z1028,Z5150,Z7830,Z1028⟩,⟨Z1918,Z5846,Z1918,Z1918⟩,⟨Z2673,Z6809,Z2673,Z2673⟩,⟨Z3639,(R Z7264 u74 74),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36125 ok36125)
