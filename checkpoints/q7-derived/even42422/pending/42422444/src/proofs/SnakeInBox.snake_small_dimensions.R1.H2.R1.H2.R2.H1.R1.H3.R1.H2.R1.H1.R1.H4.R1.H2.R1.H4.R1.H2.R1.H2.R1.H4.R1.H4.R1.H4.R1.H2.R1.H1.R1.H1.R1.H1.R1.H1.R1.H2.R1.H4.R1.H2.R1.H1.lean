import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s31355 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 92919941079177) (lf 7600878309163263246382) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979623499) (lf 115458116829196) (lf 58829979623499) (lf 58829979623499)) (lf 1153054011731837136)) (node (node (lf 1171471) (lf 783718697226534947) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 9372026966613175435342) (lf 16174686381) (lf 16174686381)) (node (lf 185823237144659) (lf 1098969576328445972) (lf 185823237144659) (lf 185823237144659)) (lf 139654822838458)) (node (node (lf 47832447049751) (lf 8043492064049366286352) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 1157516373765963798) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 107763145932836) (lf 16711885013) (lf 16711885013)) (lf 3440913)) (node (node (lf 10551816850933027094542) (lf 7600815248872875294748) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228243487) (lf 134151224066122) (lf 4228243487) (lf 4228243487)) (node (lf 1777873) (lf 137452107808836) (lf 1777873) (lf 1777873)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 8855401021365870575662) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 7231799294908138962958) (lf 59928551661581) (lf 59928551661581)) (lf 138555110105268)) (node (node (lf 113809185431687) (lf 954863182198259747) (lf 113809185431687) (lf 113809185431687)) (node (lf 102266796662930) (lf 1157516372826439688) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327135158293) (lf 115454224449556) (lf 64327135158293) (lf 64327135158293)) (lf 2089087)) (node (node (lf 6715326495144419672198) (lf 7600959357463881646096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120639513) (lf 17248321572) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051474) (lf 1098968476817113124) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3473689)) (node (node (lf 270361) (lf 7379481342685233922078) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 675614712372822024) (lf 1564861) (lf 1564861)) (node (lf 197920146980936) (lf 134156391448686) (lf 197920146980936) (lf 197920146980936)) (lf 3227975))) (node (node (node (lf 900803498022609030) (lf 711647908310794256) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61027123585039) (lf 9371864823832450269238) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731147) (lf 137448483930126) (lf 7449731147) (lf 7449731147)) (lf 17114783959)) (node (node (lf 44531361882121) (lf 1080981565829988387) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 10805673996) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 91269531746326) (lf 1761367) (lf 1761367)) (lf 2105599)) (node (node (lf 972878685320454294) (lf 7600761203478323494936) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107379) (lf 13153894433) (lf 12685107379) (lf 12685107379)) (node (lf 16980353229) (lf 7231925408891845099558) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 98967590600869) (lf 7822203205952626606120) (lf 98967590600869) (lf 98967590600869)) (node (lf 1613893) (lf 9224119709167897591816) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314407980) (lf 9076743947946906239044) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3277139))) (node (node (node (lf 42334217805837) (lf 954846689523687448) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 9150512912042392404040) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 882787994900283412) (lf 7583965261) (lf 7583965261)) (lf 69827377979483)) (node (node (lf 1466515) (lf 9297843639466133225488) (lf 1466515) (lf 1466515)) (node (lf 34638307581975) (lf 17248141326) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 801723202010497046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3416479)) (node (node (lf 14698373259) (lf 7600869289869380583448) (lf 14698373259) (lf 14698373259)) (node (lf 8389107741) (lf 16375881844) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 9224471006431507546150) (lf 14967038111) (lf 14967038111)) (lf 3506479)) (node (node (lf 819750800968704134) (lf 8855364989270316662824) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 598085) (lf 1107960283043282952) (lf 598085) (lf 598085)) (lf 69826438094895) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 7600959373956556062766) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081278475) (lf 135249326424076) (lf 50033081278475) (lf 50033081278475)) (lf 2007157)) (node (node (lf 43433863553039) (lf 963862685005709347) (lf 43433863553039) (lf 43433863553039)) (node (lf 8855234388183685070992) (lf 9372026969911710318676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118211795902611) (lf 13153894420) (lf 118211795902611) (lf 118211795902611)) (lf 114852675792889672658419804)) (node (node (lf 1252047979033067543) (lf 8043537100045640073232) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9076653869361651925142) (lf 17248206870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711884953) (lf 130852890460196) (lf 16711884953) (lf 16711884953)) (lf 3227925)) (node (node (lf 86441664369572614550765582) (lf 7600833263271384809500) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325103) (lf 1108000967859552338) (lf 12819325103) (lf 12819325103)) (node (lf 1712289) (lf 16375513162) (lf 1712289) (lf 1712289)) (lf 3473729))) (node (node (node (lf 1188989886728896521) (lf 3244411) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 130304812884133) (lf 9372026949020989390894) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 91268994875406) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 113811198697611) (lf 1144014369366392867) (lf 113811198697611) (lf 113811198697611)) (node (lf 29140480991253) (lf 1157522969896304648) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771155) (lf 135247849668628) (lf 134704738771155) (lf 134704738771155)) (lf 140204578889951)) (node (node (lf 7896026205551489900678) (lf 9371864802941729341456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622839) (lf 17248337958) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 9224317882944665042980) (lf 6241820749) (lf 6241820749)) (lf 3391773)) (node (node (lf 1319065) (lf 7896026205547059920926) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 74771756908552) (lf 2105535) (lf 2105535)) (node (lf 7449976939) (lf 137455329034356) (lf 7449976939) (lf 7449976939)) (lf 3162443))) (node (node (node (lf 1138699) (lf 927820693310300176) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 8855401025763917086774) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 9002812826777043746830) (lf 7449731087) (lf 7449731087)) (lf 1144050661371592886)) (node (node (lf 79724190736521) (lf 1144046255204073507) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 1157532865769537548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151127) (lf 9076545764274534137878) (lf 5839151127) (lf 5839151127)) (lf 3162371)) (node (node (lf 12550660253) (lf 9297861658262689251352) (lf 12550660253) (lf 12550660253)) (node (lf 138001528610995) (lf 1318986) (lf 138001528610995) (lf 138001528610995)) (node (lf 6376087631) (lf 7748515307749944885286) (lf 6376087631) (lf 6376087631)) (lf 3309863)) (node (node (lf 1368103) (lf 7379517376979811090472) (lf 1368103) (lf 1368103)) (node (lf 178126521434181) (lf 115457848393736) (lf 178126521434181) (lf 178126521434181)) (node (lf 132507057627309) (lf 9224480030123436720196) (lf 132507057627309) (lf 132507057627309)) (lf 3424597))) (node (node (node (lf 9887797121271134814221) (lf 1134990677302861848) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 3288703017) (lf 9372026963314640552008) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 1107967979624251412) (lf 14027448525) (lf 14027448525)) (lf 69827243630683)) (node (node (lf 46731190542357) (lf 7379400270195359711248) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 1098966829294845966) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 945838390623420438) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 981886983952629898) (lf 8855337958876459368472) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 12685058221) (lf 17248993398) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 115460666966066) (lf 778333) (lf 778333)) (lf 3309875)) (node (node (lf 22542605918217) (lf 8855401018067335692328) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973286921) (lf 9224317867551502254088) (lf 5973286921) (lf 5973286921)) (lf 17114734831) (lf 3309923)))) (node (node (node (node (lf 11208302727) (lf 3211639) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 7600977388355065577518) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12175256455500821782538) (lf 675618010907705358) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 68727329169461)) (node (node (lf 43433863667727) (lf 900815587817930787) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378133375302656034) (lf 9372026973210245202010) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 119861130453138) (lf 15972810772) (lf 119861130453138) (lf 119861130453138)) (lf 139105067245805)) (node (node (lf 118207768879251) (lf 7895981161854204739600) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 1157554856673509398) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770185290) (lf 7231925407792333471780) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3162391)) (node (node (lf 12819095695) (lf 8855337961075482624028) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 639585915219591176) (lf 12819292319) (lf 12819292319)) (node (lf 2023663) (lf 130855977467986) (lf 2023663) (lf 2023663)) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877965025444) (lf 9371864822732938641460) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886822541) (lf 97866064740366) (lf 130305886822541) (lf 130305886822541)) (lf 69826975031351)) (node (node (lf 7600842271574581174410) (lf 1144024264971190307) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33538661720085) (lf 1157540562082611208) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771141) (lf 1126015363751493652) (lf 134704738771141) (lf 134704738771141)) (lf 9445881521099733975230)) (node (node (lf 31337759285257) (lf 7896161305839299887120) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 1157540564095877158) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 107763280150566) (lf 8389369885) (lf 8389369885)) (lf 3408159)) (node (node (lf 417827) (lf 7896134291938117009438) (lf 417827) (lf 417827)) (node (lf 2105533) (lf 90169080578056) (lf 2105533) (lf 2105533)) (node (lf 7449960523) (lf 1071954575231631410) (lf 7449960523) (lf 7449960523)) (lf 3293515))) (node (node (node (lf 9597722763) (lf 711652306357305368) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 9372026953419035902006) (lf 131403384938639) (lf 131403384938639)) (node (lf 122059751022734) (lf 9224254820455253835790) (lf 122059751022734) (lf 122059751022734)) (lf 113643749955258445950812216)) (node (node (lf 97316510998665) (lf 5829855753602429288464) (lf 97316510998665) (lf 97316510998665)) (node (lf 1098981675520925860) (lf 1107974028415385612) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151126) (lf 10066935830) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907)) (node (node (lf 12550643851) (lf 6420178589958019465240) (lf 12550643851) (lf 12550643851)) (node (lf 4094124085) (lf 14094180434) (lf 4094124085) (lf 4094124085)) (node (lf 6375989279) (lf 1098969576328740902) (lf 6375989279) (lf 6375989279)) (lf 3375405)) (node (node (lf 1324087980348203042) (lf 9371765736944066543656) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14228717765) (lf 135249057988616) (lf 14228717765) (lf 14228717765)) (node (lf 131957301805228) (lf 1108019656671526986) (lf 131957301805228) (lf 131957301805228)) (lf 3539291))) (node (node (node (lf 112710479126669) (lf 783713199668355102) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 9371927886321861476428) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 945846087204503572) (lf 14027432137) (lf 14027432137)) (lf 13946306041455445884986)) (node (node (lf 1243039678521868309) (lf 8855139796094808195088) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 135802102669463) (lf 270356) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901717) (lf 1125982378402594838) (lf 8120901717) (lf 8120901717)) (lf 3260681)) (node (node (lf 10478164998020239958036) (lf 8855401009271242670104) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16980091053) (lf 17249026170) (lf 16980091053) (lf 16980091053)) (node (lf 1827033) (lf 135251876560946) (lf 1827033) (lf 1827033)) (lf 3359031)) (node (node (lf 26940786647049) (lf 9298239969427482083368) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502109321) (lf 90169349013516) (lf 119310502109321) (lf 119310502109321)) (lf 1974385) (lf 3309929)))) (node (node (node (node (lf 747680011046158471) (lf 3342711) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 59926403915789) (lf 8855364992568851546158) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1098956382188765198) (lf 1679437) (lf 1679437)) (lf 1675407238955171892)) (node (node (lf 9961593105864873598986) (lf 1116988373152940067) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 102816485367955) (lf 141303082745889) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995625029) (lf 945853783786012692) (lf 51132995625029) (lf 51132995625029)) (lf 9445872513900345131196)) (node (node (lf 100615985488019) (lf 7895990169053459496976) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639465) (lf 1157562553255018518) (lf 3825639465) (lf 3825639465)) (node (lf 138003676356819) (lf 9002893903664964468772) (lf 138003676356819) (lf 138003676356819)) (lf 3326231)) (node (node (lf 8191210140627843072142) (lf 9371900838335818137628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 7748272096877392019464) (lf 17114325151) (lf 17114325151)) (node (lf 8121098313) (lf 130857722298476) (lf 8121098313) (lf 8121098313)) (lf 3293509))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189316623) (lf 7896107283534492270646) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298815628) (lf 129751902421006) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1684415537855774774)) (node (node (lf 9346855575561) (lf 1144027563506122787) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 1157560353292206088) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 90170020102166) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1056895)) (node (node (lf 101715094462601) (lf 5829873772398985314328) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624193450035) (lf 11945787425) (lf 67624193450035) (lf 67624193450035)) (node (lf 14832853149) (lf 130853024677926) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 1315079681179164706) (lf 9372026940224896368670) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1450145) (lf 7231871349203642138632) (lf 1450145) (lf 1450145)) (node (lf 68727060930637) (lf 9224443991430813040690) (lf 68727060930637) (lf 68727060930637)) (lf 3539277))) (node (node (node (lf 42334217674763) (lf 819738698689306648) (lf 42334217674763) (lf 42334217674763)) (node (lf 1071953480082833550) (lf 9371864826031473524794) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130856783569038) (lf 9076743918260092289038) (lf 130856783569038) (lf 130856783569038)) (lf 1153058410315055288)) (node (node (lf 7674638256168252833928) (lf 7379382255796850196496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307680295) (lf 1157516373229092878) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631447) (lf 134150485868566) (lf 122609976631447) (lf 122609976631447)) (lf 3293443)) (node (node (lf 12550660235) (lf 8855193843688383250456) (lf 12550660235) (lf 12550660235)) (node (lf 4094074925) (lf 17248911468) (lf 4094074925) (lf 4094074925)) (node (lf 17114587355) (lf 9002956955159259398182) (lf 17114587355) (lf 17114587355)) (lf 3522861)) (node (node (lf 12282306727) (lf 8855337967672552390696) (lf 12282306727) (lf 12282306727)) (node (lf 21878128712) (lf 882780298721918984) (lf 21878128712) (lf 21878128712)) (node (lf 69826572574799) (lf 9076897093423981297774) (lf 69826572574799) (lf 69826572574799)) (lf 3440993))) (node (node (node (lf 918820095555379338) (lf 963857187447529502) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879702673) (lf 8855401038958056620110) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 882796790993436692) (lf 14027399313) (lf 14027399313)) (lf 140204578660539)) (node (node (lf 1237015) (lf 7379409277394614468624) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 97867339808788) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 7231871364596804927524) (lf 14564384969) (lf 14564384969)) (lf 3326221)) (node (node (lf 14832345229) (lf 7379409283991684235292) (lf 14832345229) (lf 14832345229)) (node (lf 4228341807) (lf 1157560356110778418) (lf 4228341807) (lf 4228341807)) (node (lf 1810649) (lf 129755526299716) (lf 1810649) (lf 1810649)) (lf 3391803)) (node (node (lf 3825541129) (lf 7600977387255553949740) (lf 3825541129) (lf 3825541129)) (node (lf 118761216090248) (lf 7748380185467472363532) (lf 118761216090248) (lf 118761216090248)) (lf 132507192107217) (lf 3211631))))) (node (node (node (node (node (lf 17314365450) (lf 3457393) (lf 17314365450) (lf 17314365450)) (node (lf 97318121824393) (lf 7896026214343152943150) (lf 97318121824393) (lf 97318121824393)) (node (lf 50032947060747) (lf 129751768203276) (lf 50032947060747) (lf 50032947060747)) (lf 1153054011731837104)) (node (node (lf 43431850270731) (lf 900812289282998307) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879653521) (lf 9372062995410194464846) (lf 11879653521) (lf 11879653521)) (node (lf 185823505580115) (lf 1107976775717404692) (lf 185823505580115) (lf 185823505580115)) (lf 2072701)) (node (node (lf 1252030385236410391) (lf 6346436645261274316816) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 135801968320663) (lf 10066599958) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 11006459940) (lf 14564368537) (lf 14564368537)) (lf 3457297)) (node (node (lf 10551960966121102950414) (lf 7822176177757792567324) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 8523341871) (lf 135250735710282) (lf 8523341871) (lf 8523341871)) (node (lf 2105561) (lf 14093533258) (lf 2105561) (lf 2105561)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577765) (lf 9150548926545760272430) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 8781325797102559870990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136355885252788)) (node (node (lf 96217938927759) (lf 963870381587218467) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 9127075848) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 129749620441108) (lf 64327135043605) (lf 64327135043605)) (lf 69827243729007)) (node (node (lf 7895918115861830975622) (lf 7822320286348798918672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 11140382753) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 1107975676206071844) (lf 6241869901) (lf 6241869901)) (lf 3490073)) (node (node (lf 270353) (lf 7600842271570151194654) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 738665108095533064) (lf 1564857) (lf 1564857)) (node (lf 197920146980904) (lf 135255903092846) (lf 197920146980904) (lf 197920146980904)) (lf 3260743))) (node (node (node (lf 900812294115631238) (lf 756683904920084496) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11142112670088899641358) (lf 7896134305132256542774) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5302214671) (lf 7231925395697705566222) (lf 5302214671) (lf 5302214671)) (lf 17114783927)) (node (node (lf 82209907356971112272592904) (lf 1117010363385823267) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 134702591025317) (lf 17248124940) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401683) (lf 6567788570245471715350) (lf 5973401683) (lf 5973401683)) (lf 2105597)) (node (node (lf 7969822190145161576584) (lf 7895909108658213191704) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 13154656324) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832738461) (lf 7748434242956652068902) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 11544101029) (lf 7895990182247599030312) (lf 11544101029) (lf 11544101029)) (node (lf 46734412161093) (lf 97865662087176) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429734148749316948012) (lf 9076870048736472842308) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3293523))) (node (node (node (lf 9887652997286160605194) (lf 963853888912646168) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288719405) (lf 9371873840927309676616) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 82468338319380) (lf 5436448785) (lf 5436448785)) (lf 69827377979451)) (node (node (lf 1728659) (lf 5829873768000938803216) (lf 1728659) (lf 1728659)) (node (lf 65424633159703) (lf 882794047180668942) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270019068054) (lf 7748434234160559046678) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3449251)) (node (node (lf 837756402579685514) (lf 7896026202248525037592) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 12685107381) (lf 17248977012) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 9224480013630762303526) (lf 17114587343) (lf 17114587343)) (lf 3162419)) (node (node (lf 1384489) (lf 9150512894450206359592) (lf 1384489) (lf 1384489)) (node (lf 4899512329) (lf 8781596009781667708936) (lf 4899512329) (lf 4899512329)) (lf 13503584177088541573198) (lf 3195235)))) (node (node (node (node (lf 9799024774) (lf 3277173) (lf 9799024774) (lf 9799024774)) (node (lf 6789194545579406164104) (lf 7896107279136445759534) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 58829174300683) (lf 137448349712396) (lf 58829174300683) (lf 58829174300683)) (lf 68727597867093)) (node (node (lf 25840603750411) (lf 1080956277062172707) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 9150666042126304673878) (lf 1466419) (lf 1466419)) (node (lf 119861130461395) (lf 606228) (lf 119861130461395) (lf 119861130461395)) (lf 114852675792889672658288700)) (node (node (lf 1252047979033116695) (lf 9297915697060171284496) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076626847213796245654) (lf 1157522970835828758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9150562459341049888920) (lf 134151425392676) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3277077)) (node (node (lf 10671546511) (lf 7600842270470639566876) (lf 10671546511) (lf 10671546511)) (node (lf 12819325087) (lf 1157560360137310318) (lf 12819325087) (lf 12819325087)) (node (lf 9445732885817342951584) (lf 16509747274) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506497))) (node (node (node (lf 1188989886728962057) (lf 3277179) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 130303739076749) (lf 9372062977818008420398) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 747675608435441678) (lf 130306155323533) (lf 130306155323533)) (lf 69827109511255)) (node (node (lf 6420178585566483398790) (lf 927851479636181027) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 882794046778015752) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785989) (lf 1071972167417741332) (lf 121510330785989) (lf 121510330785989)) (lf 140204578889919)) (node (node (lf 7896026205551422750854) (lf 7822347307946563190800) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622761) (lf 1157522971909570598) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 9224471005331995918372) (lf 8389369941) (lf 8389369941)) (lf 3440925)) (node (node (lf 1319057) (lf 7600959365160463040542) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 1098953083653881864) (lf 1548473) (lf 1548473)) (node (lf 8255283307) (lf 137455463252086) (lf 8255283307) (lf 8255283307)) (lf 3195211))) (node (node (node (lf 1006739467) (lf 1080943082922598416) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 9150548930943806783542) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 882783597256802318) (lf 131405666967695) (lf 131405666967695)) (lf 2039929)) (node (node (lf 97316511015053) (lf 1135043453861691427) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098981675520925874) (lf 1157540562351046668) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426781003799) (lf 9224119716864478986262) (lf 65426781003799) (lf 65426781003799)) (lf 3187075)) (node (node (lf 14698143901) (lf 9371648634557661675544) (lf 14698143901) (lf 14698143901)) (node (lf 16845889723) (lf 1056842) (lf 16845889723) (lf 16845889723)) (node (lf 6376087583) (lf 9002893904764476096550) (lf 6376087583) (lf 6376087583)) (lf 3326247)) (node (node (lf 30239724216359) (lf 7896026211044618059816) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521466949) (lf 129751499767816) (lf 178126521466949) (lf 178126521466949)) (node (lf 139104127393965) (lf 1098993765584617546) (lf 139104127393965) (lf 139104127393965)) (lf 3424599))) (node (node (node (lf 95117487743115) (lf 1143997876691820568) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 8855365009061525962828) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 747687700647411732) (lf 14027448521) (lf 14027448521)) (lf 69827243630651)) (node (node (lf 46732801155093) (lf 7600761199080276983824) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 1107974028549603342) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 1071939182068842518) (lf 5973401685) (lf 5973401685)) (lf 3383707)) (node (node (lf 981886983818330250) (lf 9371864807339775852568) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 12685058205) (lf 16778215457) (lf 12685058205) (lf 12685058205)) (node (lf 778329) (lf 129754318340146) (lf 778329) (lf 778329)) (lf 3326259)) (node (node (lf 2751782949) (lf 9150548923247225389096) (lf 2751782949) (lf 2751782949)) (node (lf 598025) (lf 78074720927756) (lf 598025) (lf 598025)) (lf 17114718415) (lf 3342691)))) (node (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802173576) (lf 9371864819434403758126) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12175328513094859710474) (lf 9529622542) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1675407239156768852)) (node (node (lf 9961448981879765196810) (lf 927837185984806947) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1378133375436873762) (lf 9372063014101892137072) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1744981) (lf 16375513108) (lf 1744981) (lf 1744981)) (lf 139105067180253)) (node (node (lf 100615985504407) (lf 7379481334988652527632) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 1157555956185153558) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139091) (lf 7748434241857140441124) (lf 138003542139091) (lf 138003542139091)) (lf 3211543)) (node (node (lf 14966579343) (lf 7600977378459460927516) (lf 14966579343) (lf 14966579343)) (node (lf 17114325175) (lf 78074452492296) (lf 17114325175) (lf 17114325175)) (node (lf 1958055) (lf 134154512400466) (lf 1958055) (lf 1958055)) (lf 3195205))) (node (node (node (lf 110510650499207) (lf 3441021) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877965025420) (lf 9371900851529957670964) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629901) (lf 107761669537806) (lf 130306960629901) (lf 130306960629901)) (lf 1684415537923154006)) (node (node (lf 7600842271574581174406) (lf 1117004865827602467) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64324987297813) (lf 1157554855733985288) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 1108016358136594452) (lf 134705007206597) (lf 134705007206597)) (lf 9445881521099197104318)) (node (node (lf 84628054252200188107210772) (lf 8855391997673941401616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 1157559255793827878) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 11140677670) (lf 14832853205) (lf 14832853205)) (lf 3490079)) (node (node (lf 1351717) (lf 8855364983772758523934) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 7748371176069194350600) (lf 1515697) (lf 1515697)) (node (lf 8255266891) (lf 1098976173398507570) (lf 8255266891) (lf 8255266891)) (lf 3342667))) (node (node (node (lf 1155211) (lf 756688302966595608) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 9372062982216054931510) (lf 131404458745999) (lf 131404458745999)) (node (lf 130855844044942) (lf 945833992576909326) (lf 130855844044942) (lf 130855844044942)) (lf 1153058410315284696)) (node (node (lf 7674566190327676371080) (lf 6198790635077291409424) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 88520215658510) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 115458787917846) (lf 135804250415315) (lf 135804250415315)) (lf 3252619)) (node (node (lf 14698127499) (lf 6641539518842936737816) (lf 14698127499) (lf 14698127499)) (node (lf 4094124077) (lf 17248698450) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 1107976775717699622) (lf 8523603999) (lf 8523603999)) (lf 3391789)) (node (node (lf 100617059377319) (lf 7822257249148155150376) (lf 100617059377319) (lf 100617059377319)) (node (lf 14228750533) (lf 137448081276936) (lf 14228750533) (lf 14228750533)) (node (lf 138554371571884) (lf 9076861049233799479378) (lf 138554371571884) (lf 138554371571884)) (lf 3318163))) (node (node (node (lf 112711552868493) (lf 819741997224189982) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 9372026965513663807564) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1107975676205760532) (lf 16174948557) (lf 16174948557)) (lf 13946297033705294348346)) (node (node (lf 10182981059645553180693) (lf 9297861653864642740240) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 105015642841255) (lf 1318932) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 9076870023447705403414) (lf 8120901705) (lf 8120901705)) (lf 3293449)) (node (node (lf 10478164998020239958028) (lf 9298239960631389061144) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091037) (lf 97867340005426) (lf 16980091037) (lf 16980091037)) (node (lf 1827025) (lf 137450899849266) (lf 1827025) (lf 1827025)) (lf 3408183)) (node (node (lf 31338833158153) (lf 9372026945722454507560) (lf 31338833158153) (lf 31338833158153)) (node (lf 118761216090308) (lf 7231862344203410636812) (lf 118761216090308) (lf 118761216090308)) (lf 7584211053) (lf 3342697)))) (node (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672459788) (lf 9150512897748741242926) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928551710789) (lf 1107963581577723918) (lf 59928551710789) (lf 59928551710789)) (lf 136905641074869)) (node (node (lf 96216999387275) (lf 1144009971319816227) (lf 96216999387275) (lf 96216999387275)) (node (lf 102266796671155) (lf 1157502079175065608) (lf 102266796671155) (lf 102266796671155)) (node (lf 51132995624981) (lf 1107983372787269652) (lf 51132995624981) (lf 51132995624981)) (lf 9445872513900345000124)) (node (node (lf 118208171532435) (lf 7600878292670588829712) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639541) (lf 11006148641) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 9076680879959936892964) (lf 14967070931) (lf 14967070931)) (lf 3375385)) (node (node (lf 1318945) (lf 8855401011470265925660) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 8781289765007005958152) (lf 516145) (lf 516145)) (node (lf 8121098281) (lf 134156257230956) (lf 8121098281) (lf 8121098281)) (lf 3342661))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026184060943) (lf 8855337975369133785142) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898083468) (lf 130851414065166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114800375)) (node (node (lf 26939175854093) (lf 963886874261880867) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025331) (lf 141296639574028) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098997070630109380) (lf 6567779563046216957974) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1056893)) (node (node (lf 119307280507017) (lf 6346382606463792283672) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414164371881812018) (lf 11946696754) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 14832804045) (lf 134151559610406) (lf 14832804045) (lf 14832804045)) (lf 3260709)) (node (node (lf 1315079681447600162) (lf 9372062969021915398174) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 2105521) (lf 7748380183268449107976) (lf 2105521) (lf 2105521)) (node (lf 68727060930605) (lf 9224480020227832070194) (lf 68727060930605) (lf 68727060930605)) (lf 3162451))) (node (node (node (lf 24740957921293) (lf 837753097467224088) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176731410574) (lf 9372026955618059157562) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 9076870019049658892302) (lf 5436465225) (lf 5436465225)) (lf 1153058410180837560)) (node (node (lf 1237139) (lf 7526956208386795044880) (lf 1237139) (lf 1237139)) (node (lf 30239992635415) (lf 9529729038) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 135249997512726) (lf 135804116164759) (lf 135804116164759)) (lf 3318163)) (node (node (lf 14698143883) (lf 7527046284777389129752) (lf 14698143883) (lf 14698143883)) (node (lf 8389107765) (lf 15972810785) (lf 8389107765) (lf 8389107765)) (node (lf 14967070879) (lf 9076743931454231822374) (lf 14967070879) (lf 14967070879)) (lf 3359023)) (node (node (lf 11342766215) (lf 9371846801737359360040) (lf 11342766215) (lf 11342766215)) (node (lf 21878194248) (lf 7748515291257270468616) (lf 21878194248) (lf 21878194248)) (lf 69826572574767) (lf 3473761))) (node (node (node (lf 918828891648401546) (lf 1080950779503992862) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174686383) (lf 9150548944137946316878) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 91264431472660) (lf 16174948497) (lf 16174948497)) (lf 139654890217690)) (node (node (lf 30238650343447) (lf 7526983229984559317008) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418983) (lf 10805133332) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 7748380198661611896868) (lf 16711885015) (lf 16711885015)) (lf 3211535)) (node (node (lf 990895282853224588) (lf 7526983236581629083676) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 1157562555134066738) (lf 4228341791) (lf 4228341791)) (node (lf 1810641) (lf 130855037943876) (lf 1810641) (lf 1810641)) (lf 3473723)) (node (node (lf 89462576903014139050622984) (lf 9371864818334892130348) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 972891882211803272) (lf 97865930522636) (lf 972891882211803272) (lf 972891882211803272)) (lf 132507192107185) (lf 3244399))))) (node (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 9150404811357684154414) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829040082955) (lf 130851279847436) (lf 58829040082955) (lf 58829040082955)) (lf 1153054011731607728)) (node (node (lf 25840603766799) (lf 927833887449874467) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686377) (lf 9150548947436481200212) (lf 16174686377) (lf 16174686377)) (node (lf 185823505596499) (lf 1125991174495322132) (lf 185823505596499) (lf 185823505596499)) (lf 68727732084845)) (node (node (lf 1252047977422454807) (lf 6420223621556246741008) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 7010591510958326464662) (lf 10805755926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 115459727441956) (lf 16711885001) (lf 16711885001)) (lf 3178773)) (node (node (lf 10551960982613844549654) (lf 7895963154052764991516) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8523341855) (lf 1157555960211685458) (lf 8523341855) (lf 8523341855)) (node (lf 1777825) (lf 15838576714) (lf 1777825) (lf 1777825)) (lf 3408193))) (node (node (node (lf 1188972293469110281) (lf 3187075) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 130304007577741) (lf 9371909855430677545006) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 9076473702282449567758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 138554908508340)) (node (node (lf 113810124972175) (lf 1080963973643681827) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638579237) (lf 10805641224) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400518164) (lf 130849266286612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 115457138711704186097745982)) (node (node (lf 7896026205551489900690) (lf 7600977371862391160848) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639145) (lf 11141390374) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 9002956954059747770404) (lf 8389369947) (lf 8389369947)) (lf 3522841)) (node (node (lf 1319071) (lf 7895990176750040891422) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 747672307484491784) (lf 1564849) (lf 1564849)) (node (lf 197919609782312) (lf 137454926381166) (lf 197919609782312) (lf 197919609782312)) (lf 3293511))) (node (node (node (lf 900812294652502150) (lf 783705503086960656) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142328850567662002190) (lf 8855364996966898057270) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61029271330891) (lf 801718803963985934) (lf 61029271330891) (lf 61029271330891)) (lf 140204310192311)) (node (node (lf 82209907429036952849072140) (lf 1144031961552699427) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702859460773) (lf 1157522970164740108) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376054867) (lf 7748380190965030502422) (lf 6376054867) (lf 6376054867)) (lf 2105593)) (node (node (lf 972878685320454280) (lf 8043483061248158040088) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845873339) (lf 13154394180) (lf 16845873339) (lf 16845873339)) (node (lf 16980353181) (lf 9076599816266155704358) (lf 16980353181) (lf 16980353181)) (lf 3227943)) (node (node (lf 12080971941) (lf 8855220874082240544808) (lf 12080971941) (lf 12080971941)) (node (lf 1459212463857270853) (lf 107761266884616) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 13429788191944845393964) (lf 9224444001326417690692) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3342675))) (node (node (node (lf 9887797112474236461066) (lf 1080947480969109528) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288719401) (lf 8855401035659521736776) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 945838390622994452) (lf 5436416017) (lf 5436416017)) (lf 68727732002907)) (node (node (lf 14161436819) (lf 6198808649475800924176) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 1071945231530573838) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568621101206) (lf 9224173760060007530518) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3482023)) (node (node (lf 981871590655541386) (lf 9371765728147973521432) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 12685107373) (lf 16509747233) (lf 12685107373) (lf 12685107373)) (node (lf 14966972575) (lf 107764085456946) (lf 14966972575) (lf 14966972575)) (lf 3195187)) (node (node (lf 26940786663461) (lf 9298086847040151207976) (lf 26940786663461) (lf 26940786663461)) (node (lf 663625) (lf 9002956938666584981512) (lf 663625) (lf 663625)) (lf 13503521126143666798638) (lf 3228003)))) (node (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 828759099802173604) (lf 8855337970971087274030) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 58829979607051) (lf 7231925394598193938444) (lf 58829979607051) (lf 58829979607051)) (lf 68727597867061)) (node (node (lf 43432789794827) (lf 1116985074618007587) (lf 43432789794827) (lf 43432789794827)) (node (lf 32439284441139) (lf 9372026971011221946454) (lf 32439284441139) (lf 32439284441139)) (node (lf 117661972979858) (lf 14093533204) (lf 117661972979858) (lf 117661972979858)) (lf 114852675792889672121417788)) (node (node (lf 87421443301523) (lf 6420241635954756255760) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 945844442500841494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 135250937036836) (lf 1794139) (lf 1794139)) (lf 3293461)) (node (node (lf 12819095703) (lf 9371756723147742019612) (lf 12819095703) (lf 12819095703)) (node (lf 17114325179) (lf 76974940848136) (lf 17114325179) (lf 17114325179)) (node (lf 876579) (lf 16778215498) (lf 876579) (lf 876579)) (lf 3522881))) (node (node (node (lf 9740205152083657228297) (lf 3375485) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 130304812884109) (lf 9150404814656219037748) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 9076545759876487626766) (lf 130306960629957) (lf 130306960629957)) (lf 69827109511223)) (node (node (lf 7600770206283894702214) (lf 1080973869248479267) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64324987412501) (lf 1157532865501102088) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206611) (lf 1098993765584617492) (lf 134705007206611) (lf 134705007206611)) (lf 140204578824415)) (node (node (lf 1253401) (lf 9150512881256066826256) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 882796797234806822) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 9224480012531250675748) (lf 6241820701) (lf 6241820701)) (lf 3490077)) (node (node (lf 303139) (lf 7600977379558972555294) (lf 303139) (lf 303139)) (node (lf 1548465) (lf 1107960283042840584) (lf 1548465) (lf 1548465)) (node (lf 7315742795) (lf 882803388466102322) (lf 7315742795) (lf 7315742795)) (lf 3244363))) (node (node (node (lf 5033271307) (lf 1116971880478433296) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221903) (lf 9298122883533751631926) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491791) (lf 8781532962685419290638) (lf 131406606491791) (lf 131406606491791)) (lf 8121147509)) (node (node (lf 97316511015049) (lf 1144050653250650147) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098979476296319140) (lf 1157554856002420748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65427317907479) (lf 97866601611286) (lf 65427317907479) (lf 65427317907479)) (lf 3195139)) (node (node (lf 12550643859) (lf 6198817661073102192664) (lf 12550643859) (lf 12550643859)) (node (lf 16845856947) (lf 2105418) (lf 16845856947) (lf 16845856947)) (node (lf 6376054863) (lf 9076680881059448520742) (lf 6376054863) (lf 6376054863)) (lf 3375401)) (node (node (lf 1324083581899038754) (lf 8855256902879259574312) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 117111747322053) (lf 130851011411976) (lf 117111747322053) (lf 117111747322053)) (node (lf 138554573168844) (lf 1108000964973576266) (lf 138554573168844) (lf 138554573168844)) (lf 3359067))) (node (node (node (lf 112711552835723) (lf 1080949679992365084) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 9298086866831360507980) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 11006148628) (lf 16174948559) (lf 16174948559)) (lf 67627146502203)) (node (node (lf 46732801187861) (lf 7822122127965194256400) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 91270269943828) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401673) (lf 1098960780235718678) (lf 5973401673) (lf 5973401673)) (lf 3178761)) (node (node (lf 981886983952547978) (lf 8855364980474223640600) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 16980091061) (lf 16778535034) (lf 16980091061) (lf 16980091061)) (node (lf 106390194915959185433296928) (lf 130853829984306) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391797)) (node (node (lf 26940786663433) (lf 9298122875837170237480) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899512329) (lf 9395404812) (lf 4899512329) (lf 4899512329)) (lf 16040714415) (lf 3178857)))) (node (node (node (node (lf 11208351879) (lf 3277175) (lf 11208351879) (lf 11208351879)) (node (lf 828759099802157192) (lf 7896134300734210031662) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12175328519691929477130) (lf 801718802353127438) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 1675407239156768820)) (node (node (lf 9961593097067841052682) (lf 963865983540641827) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 102816619602099) (lf 9372081028500401651824) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369477) (lf 16509747220) (lf 48933972369477) (lf 48933972369477)) (lf 139105067180221)) (node (node (lf 118208171548823) (lf 7527055287578597376016) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 1157559254720086038) (lf 3825655833) (lf 3825655833)) (node (lf 14832853203) (lf 7748515306650433257508) (lf 14832853203) (lf 14832853203)) (lf 3277079)) (node (node (lf 105014031999119) (lf 9371864809538799108124) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 6567680476157833232392) (lf 12819226783) (lf 12819226783)) (node (lf 2023591) (lf 135254024044626) (lf 2023591) (lf 2023591)) (lf 3227973))) (node (node (node (lf 110512261111943) (lf 3473789) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709976289488437388) (lf 9372026952319524274228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472298815684) (lf 9530064910) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1684415537923153974)) (node (node (lf 7600842271574514024582) (lf 1080977167783411747) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93091568025198314593337380) (lf 1157559253780561928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 1108019656671526932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881518900173848766)) (node (node (lf 84628054252200188107210760) (lf 9298113855443775946768) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 1157560355305472038) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 115459861659686) (lf 14832853197) (lf 14832853197)) (lf 3522847)) (node (node (lf 29140078370853) (lf 9150512888952648220702) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515681) (lf 91268592222216) (lf 1515681) (lf 1515681)) (node (lf 1941613) (lf 1107983372787466290) (lf 1941613) (lf 1941613)) (lf 3391821))) (node (node (node (lf 1171595) (lf 783709901133471768) (lf 1171595) (lf 1171595)) (node (lf 855780697969049742) (lf 9372080996614564446262) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1071978771065200782) (lf 1125977980356083726) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 1153058410315284664)) (node (node (lf 7674638256168252850316) (lf 6346364587667236257808) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772796967) (lf 1157507577135939598) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 129752439291926) (lf 119311441748119) (lf 119311441748119)) (lf 3260675)) (node (node (lf 14698373277) (lf 7600770210677578252312) (lf 14698373277) (lf 14698373277)) (node (lf 4094124061) (lf 15838576673) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 8707809049979369701414) (lf 14967070935) (lf 14967070935)) (lf 3457325)) (node (node (lf 96218610196615) (lf 7600959370658021179432) (lf 96218610196615) (lf 96218610196615)) (node (lf 5839118409) (lf 801715505429102600) (lf 5839118409) (lf 5839118409)) (node (lf 1135039063399170220) (lf 9003083080138081812562) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 900806791724818462) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 9372062994310682837068) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 11140382740) (lf 14027432081) (lf 14027432081)) (lf 140204713140411)) (node (node (lf 1243039680132481045) (lf 6198817656675055681552) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 105015642841239) (lf 1056788) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901657) (lf 9224443976037650251798) (lf 8120901657) (lf 8120901657)) (lf 3326217)) (node (node (lf 85837127663781805736230924) (lf 9372026936926361485336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 1157559256599134258) (lf 1564735) (lf 1564735)) (node (lf 2105567) (lf 13153943620) (lf 2105567) (lf 2105567)) (lf 3424567)) (node (node (lf 2751766537) (lf 9372062974519473537064) (lf 2751766537) (lf 2751766537)) (node (lf 114362699776136) (lf 91268860657676) (lf 114362699776136) (lf 114362699776136)) (lf 7584210993) (lf 3178861)))) (node (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532865974057410572) (lf 9298086850338686091310) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 42336231399437) (lf 1125977980355641358) (lf 42336231399437) (lf 42336231399437)) (lf 139104664330421)) (node (node (lf 87420906365063) (lf 963869282075574307) (lf 87420906365063) (lf 87420906365063)) (node (lf 100067639189650) (lf 725157614459142152) (lf 100067639189650) (lf 100067639189650)) (node (lf 64327135158341) (lf 107757106135060) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513899808129212)) (node (node (lf 118208171532423) (lf 7896026197850478526480) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825541145) (lf 11007172644) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 945846087204814884) (lf 16846151899) (lf 16846151899)) (lf 3408153)) (node (node (lf 270367) (lf 9372026939125384740892) (lf 270367) (lf 270367)) (node (lf 1056831) (lf 9076437670186895654920) (lf 1056831) (lf 1056831)) (node (lf 7583899689) (lf 135255768875116) (lf 7583899689) (lf 7583899689)) (lf 3162439))) (node (node (node (lf 110512261243017) (lf 3506559) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637770711055) (lf 9150485880549023481910) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 134149948997646) (lf 1695823) (lf 1695823)) (lf 140204444672183)) (node (node (lf 44531361898509) (lf 1080980466318344227) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996995749) (lf 1157507577001721868) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269653364932) (lf 7231862349700968775702) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1056889)) (node (node (lf 828750302635278472) (lf 7379400274593406222360) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104751533025091634) (lf 11946434610) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16980353237) (lf 135251071254566) (lf 16980353237) (lf 16980353237)) (lf 3309861)) (node (node (lf 99517413531813) (lf 7379481348182792060968) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 9002758780282980319240) (lf 2105505) (lf 2105505)) (node (lf 62129722466349) (lf 1071964470836281412) (lf 62129722466349) (lf 62129722466349)) (lf 3195219))) (node (node (node (lf 42333143965709) (lf 900803493189935128) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 9371864833728054919240) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465169) (lf 9224443971639603740686) (lf 5436465169) (lf 5436465169)) (lf 2056315)) (node (node (lf 12013723795) (lf 7600743184681767469072) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 10805690382) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568621101266) (lf 137449020801046) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3326211)) (node (node (lf 14698373279) (lf 7379481339386699038744) (lf 14698373279) (lf 14698373279)) (node (lf 4094009373) (lf 15973228654) (lf 4094009373) (lf 4094009373)) (node (lf 14967038159) (lf 9076861025044543668262) (lf 14967038159) (lf 14967038159)) (lf 3440943)) (node (node (lf 12282355879) (lf 9371864816135868874792) (lf 12282355879) (lf 12282355879)) (node (lf 21878194254) (lf 9002893888271801679880) (lf 21878194254) (lf 21878194254)) (lf 62129856700463) (lf 3514795))) (node (node (node (lf 918828892453707914) (lf 1116979577059827742) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879686313) (lf 9371909873022863589454) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 945847186716147732) (lf 1728595) (lf 1728595)) (lf 139654890217658)) (node (node (lf 47830836387863) (lf 7600770206279531741200) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418967) (lf 141303082745876) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384921) (lf 9002758795676143108132) (lf 14564384921) (lf 14564384921)) (lf 3244303)) (node (node (lf 1302559) (lf 7600770212876601507868) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 1157559257807093828) (lf 4228309039) (lf 4228309039)) (node (lf 2105565) (lf 134153572876356) (lf 2105565) (lf 2105565)) (lf 3506491)) (node (node (lf 97318121824421) (lf 9372026947921477763116) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829174317131) (lf 107761535320076) (lf 58829174317131) (lf 58829174317131)) (lf 132507191877809) (lf 3285391))))) (node (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 7600896323561772761134) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979639883) (lf 134149814779916) (lf 58829979639883) (lf 58829979639883)) (lf 1153054011597390000)) (node (node (lf 43432789811215) (lf 954855485616750627) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 9298239993616737894484) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 11945787412) (lf 120410953392339) (lf 120410953392339)) (lf 68727329366077)) (node (node (lf 10256777044239291973655) (lf 7822176171160722800656) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 9076653869361651925158) (lf 10067386390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 129753378816036) (lf 14564270233) (lf 14564270233)) (lf 3195157)) (node (node (lf 10551960982613844549646) (lf 9297915703657241051164) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819325111) (lf 1157559258746617938) (lf 12819325111) (lf 12819325111)) (node (lf 2105553) (lf 15972810826) (lf 2105553) (lf 2105553)) (lf 3440961))) (node (node (node (lf 1188989885655154697) (lf 3219847) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 103915460010125) (lf 9150666020136072118318) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 90169483231246) (lf 130306155323589) (lf 130306155323589)) (lf 1135043461982617780)) (node (node (lf 96217938911371) (lf 1116992771199516707) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661834789) (lf 801729253485199368) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311307530437) (lf 134148203823124) (lf 119311307530437) (lf 119311307530437)) (lf 140204578889967)) (node (node (lf 7896026202252887867526) (lf 7896125277042280857616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 11141128230) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 9076743930354720194596) (lf 6241869853) (lf 6241869853)) (lf 3375389)) (node (node (lf 1319069) (lf 7600878300367170224158) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 9126969352) (lf 1564833) (lf 1564833)) (node (lf 197920146653224) (lf 135256305746036) (lf 197920146653224) (lf 197920146653224)) (lf 3342663))) (node (node (node (lf 900812294652559497) (lf 900799095143424016) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11142328850567594819598) (lf 9371900852629469298742) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028197556239) (lf 8781451897892126474254) (lf 61028197556239) (lf 61028197556239)) (lf 16577650871)) (node (node (lf 82209907429036952849055752) (lf 1117024657037197347) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 846777897163571364) (lf 882794047046451212) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7986667603) (lf 8781397859094644441110) (lf 7986667603) (lf 7986667603)) (lf 2105585)) (node (node (lf 10671595667) (lf 8855139800492854706200) (lf 10671595667) (lf 10671595667)) (node (lf 12819325107) (lf 606241) (lf 12819325107) (lf 12819325107)) (node (lf 6376087639) (lf 9224173768856100552742) (lf 6376087639) (lf 6376087639)) (lf 3260711)) (node (node (lf 12081004709) (lf 9150368779262130241576) (lf 12081004709) (lf 12081004709)) (node (lf 178125984563269) (lf 9127411720) (lf 178125984563269) (lf 178125984563269)) (node (lf 139104396091597) (lf 9076897070334237114436) (lf 139104396091597) (lf 139104396091597)) (lf 3391829))) (node (node (node (lf 9887797121270329483274) (lf 1116976278524944408) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288719377) (lf 9150548940839411433544) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 1071939182068416532) (lf 7583965201) (lf 7583965201)) (lf 68727731871803)) (node (node (lf 29139004497941) (lf 6420169578360718196752) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1157555955648282638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 882787995303313430) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3514795)) (node (node (lf 981886983952629906) (lf 7379535382582227583000) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 16980091067) (lf 16510099574) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 11945984050) (lf 17114587295) (lf 17114587295)) (lf 3277107)) (node (node (lf 31338833174565) (lf 9298113868637915480104) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436416009) (lf 9076743914961557405704) (lf 5436416009) (lf 5436416009)) (lf 13503584176538449985582) (lf 3260771)))) (node (node (node (node (lf 10134560903) (lf 3342709) (lf 10134560903) (lf 10134560903)) (node (lf 792726454291169416) (lf 9150485876150976970798) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12175328519692063703115) (lf 882782497745174540) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 66528305913909)) (node (node (lf 43433863536651) (lf 1144006672784883747) (lf 43433863536651) (lf 43433863536651)) (node (lf 1378131176279400482) (lf 9372062999808240975958) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 119860996235410) (lf 15838576660) (lf 119860996235410) (lf 119860996235410)) (lf 114852675792886373586534460)) (node (node (lf 100615582834835) (lf 7600833256674315042832) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1157540563022135318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694859) (lf 137449960325156) (lf 67626072694859) (lf 67626072694859)) (lf 3326229)) (node (node (lf 14966579351) (lf 9371765730346996776988) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 630578719588712456) (lf 12819292335) (lf 12819292335)) (node (lf 23757406242) (lf 129756465823826) (lf 23757406242) (lf 23757406242)) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (node (lf 846773498580074636) (lf 9371765743541136310324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 9224119712466432475150) (lf 121509793800333) (lf 121509793800333)) (lf 66528440148023)) (node (node (lf 7600842263877932630150) (lf 1117002666804314147) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 88519813447688) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 1108000964973576212) (lf 134704470319301) (lf 134704470319301)) (lf 140204578824383)) (node (node (lf 13745439023113) (lf 9298086833846011674640) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 945847192018108454) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 97867675353126) (lf 8389369933) (lf 8389369933)) (lf 3359007)) (node (node (lf 319523) (lf 9371864810638310735902) (lf 319523) (lf 319523)) (node (lf 1548449) (lf 82472499068936) (lf 1548449) (lf 1548449)) (node (lf 8255299691) (lf 945853783786209330) (lf 8255299691) (lf 8255299691)) (lf 3260747))) (node (node (node (lf 5033287691) (lf 702645107102547992) (lf 5033287691) (lf 5033287691)) (node (lf 105015105872015) (lf 9150666024534118629430) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783577295) (lf 9076680867865308987406) (lf 130856783577295) (lf 130856783577295)) (lf 8121147449)) (node (node (lf 114908697059465) (lf 5756068777307456864272) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675319574692) (lf 1157559254048997388) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7986667543) (lf 107762206408726) (lf 7986667543) (lf 7986667543)) (lf 3219847)) (node (node (lf 14698127507) (lf 6346391613663047041048) (lf 14698127507) (lf 14698127507)) (node (lf 1126004373065261234) (lf 14093533217) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6376054815) (lf 9224254833649393369126) (lf 6376054815) (lf 6376054815)) (lf 3424553)) (node (node (lf 1324087979945549858) (lf 9150404808059149271080) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 13691846853) (lf 134149546344456) (lf 13691846853) (lf 13691846853)) (node (lf 138554573168812) (lf 1099009158747635786) (lf 138554573168812) (lf 138554573168812)) (lf 3391835))) (node (node (node (lf 95118293082253) (lf 1116978477548199964) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 9371900864724097204300) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 90164919828500) (lf 14027448465) (lf 14027448465)) (lf 13946306041455445885018)) (node (node (lf 1243022086335823893) (lf 7895909104260166680592) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 101717107859607) (lf 141298384551956) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 1107967979624677398) (lf 8120901719) (lf 8120901719)) (lf 3211529)) (node (node (lf 1286173) (lf 8855392002071987912728) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 16778272890) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 134152364916786) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 2751782921) (lf 9371909852132142661672) (lf 2751782921) (lf 2751782921)) (node (lf 114912455598217) (lf 82472767504396) (lf 114912455598217) (lf 114912455598217)) (lf 1144046262788145326) (lf 3211625)))) (node (node (node (node (lf 11208417415) (lf 3309943) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 8043708253324154880046) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063694858) (lf 1071934784021889038) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1675405039931916340)) (node (node (lf 9961593105863934074890) (lf 1080959575597105187) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 100617462112403) (lf 1319041) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369429) (lf 16778215444) (lf 48933972369429) (lf 48933972369429)) (lf 139104664527037)) (node (node (lf 118209782161559) (lf 7600842263873569800208) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639543) (lf 1157560354231730198) (lf 8120639543) (lf 8120639543)) (node (lf 16846135515) (lf 8781532974780047196196) (lf 16846135515) (lf 16846135515)) (lf 3293463)) (node (node (lf 122606218043535) (lf 8855364982673246896156) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 7231763262812585050120) (lf 17114325167) (lf 17114325167)) (node (lf 16510730406) (lf 137453047332946) (lf 16510730406) (lf 16510730406)) (lf 3260741))) (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 7896044233139708969014) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 115458251046926) (lf 990906280989720716) (lf 990906280989720716)) (lf 1684412239320891446)) (node (node (lf 1187857) (lf 1117005965339246627) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 1107974028146950152) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 990910679573217476) (lf 1126035154961088532) (lf 990910679573217476) (lf 990910679573217476)) (lf 2105473)) (node (node (lf 84628054252200188107194376) (lf 9372026932528314974224) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624059232307) (lf 1157562554328760358) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980353243) (lf 129753513033766) (lf 16980353243) (lf 16980353243)) (lf 3178789)) (node (node (lf 1315075283132653602) (lf 9298086841542593069086) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 2105529) (lf 6567788562548890320904) (lf 2105529) (lf 2105529)) (node (lf 68727060930667) (lf 8707809056576439468082) (lf 68727060930667) (lf 68727060930667)) (lf 3490125))) (node (node (node (lf 1155085) (lf 810731499300347928) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 8855337977568157040698) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071978771065200782) (lf 8781596013080202592270) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 9445854497302812229816)) (node (node (lf 7674638256168252850312) (lf 6420151563962208682000) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 31339772698647) (lf 747686058359308302) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068499) (lf 130851950936086) (lf 135804653068499) (lf 135804653068499)) (lf 3285391)) (node (node (lf 14698143891) (lf 7379454317788934766616) (lf 14698143891) (lf 14698143891)) (node (lf 8389107771) (lf 15839010924) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 8781596026274342125606) (lf 14967070927) (lf 14967070927)) (lf 3506477)) (node (node (lf 11745435815) (lf 7896107275837910876200) (lf 11745435815) (lf 11745435815)) (node (lf 179226167328840) (lf 8781451894593591590920) (lf 179226167328840) (lf 179226167328840)) (node (lf 1957999) (lf 9076870056433054236754) (lf 1957999) (lf 1957999)) (lf 3408225))) (node (node (node (lf 774704907479523466) (lf 927828389891694622) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702697) (lf 9372081008709192351820) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 801731996492808212) (lf 16174948553) (lf 16174948553)) (lf 139105067032763)) (node (node (lf 1243039680132513813) (lf 6346391609265000529936) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 135802505322675) (lf 2105364) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564384981) (lf 91270471270436) (lf 14564384981) (lf 14564384981)) (lf 3244301)) (node (node (lf 12684861581) (lf 6346391615862070296604) (lf 12684861581) (lf 12684861581)) (node (lf 4228341815) (lf 1107983375673507890) (lf 4228341815) (lf 4228341815)) (node (lf 1826977) (lf 115461874925636) (lf 1826977) (lf 1826977)) (lf 3359035)) (node (node (lf 3288670217) (lf 9371765739143089799212) (lf 3288670217) (lf 3288670217)) (node (lf 118760746287240) (lf 747674508923813900) (lf 118760746287240) (lf 118760746287240)) (lf 111225898279995991998988336) (lf 3244397)))) (node (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 9371873826633658515502) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 82472901722126) (lf 59928551710733) (lf 59928551710733)) (lf 138555110105300)) (node (node (lf 96216999387271) (lf 900819985864507427) (lf 96216999387271) (lf 96216999387271)) (node (lf 102266662445202) (lf 141296371138568) (lf 102266662445202) (lf 102266662445202)) (node (lf 46734814781461) (lf 1107993268392067092) (lf 46734814781461) (lf 46734814781461)) (lf 9445872510601273245884)) (node (node (lf 118209782210711) (lf 9371765723749927010320) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639529) (lf 11006910500) (lf 8120639529) (lf 8120639529)) (node (lf 16846119123) (lf 1071946878650236964) (lf 16846119123) (lf 16846119123)) (lf 3424537)) (node (node (lf 270365) (lf 7527046288075924013086) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 9224011622776840503304) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8120770601) (lf 137454792163436) (lf 8120770601) (lf 8120770601)) (lf 3211591))) (node (node (node (lf 756688309946753158) (lf 684626310546522128) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 61026049777679) (lf 9371846809433940754486) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806795) (lf 135249460641806) (lf 61028331806795) (lf 61028331806795)) (lf 136905775308983)) (node (node (lf 26939175854089) (lf 1117009263874179107) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702859460787) (lf 9395511308) (lf 134702859460787) (lf 134702859460787)) (node (lf 1098999269854716100) (lf 7748371183765775745046) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1056881)) (node (node (lf 972865490711134344) (lf 7526974227183351070744) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414197357364871227) (lf 17248436274) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14832803997) (lf 137450094542886) (lf 14832803997) (lf 14832803997)) (lf 3326245)) (node (node (lf 98967590600869) (lf 7600842277067709333544) (lf 98967590600869) (lf 98967590600869)) (node (lf 9445588753034933305504) (lf 9076545756577952743432) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68726792233005) (lf 1107993268392116292) (lf 68726792233005) (lf 68726792233005)) (lf 3227987))) (node (node (node (lf 42334217707533) (lf 927825091356811288) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664227982) (lf 8855365006862502707272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448841) (lf 10066509844) (lf 5436448841) (lf 5436448841)) (lf 69827377979499)) (node (node (lf 14161207443) (lf 7895891089861657165840) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 9530515470) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962176150) (lf 7231925400095752077334) (lf 999917878962176150) (lf 999917878962176150)) (lf 3350935)) (node (node (lf 14698373267) (lf 7600842268271616311320) (lf 14698373267) (lf 14698373267)) (node (lf 8389107757) (lf 17248927854) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 9076897053841562697766) (lf 17114587351) (lf 17114587351)) (lf 3457327)) (node (node (lf 12282290311) (lf 7896134297435675148328) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 945830694042025992) (lf 1646665) (lf 1646665)) (lf 69826438324303) (lf 3539297))) (node (node (node (lf 918828892453732493) (lf 1144001175226703902) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686289) (lf 9150666037728258162766) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 1071947978161569812) (lf 50033618231379) (lf 50033618231379)) (lf 138555311210682)) (node (node (lf 47832447000599) (lf 7895918111459421437968) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 141303619682324) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 97867541135396) (lf 14564368585) (lf 14564368585)) (lf 3408145)) (node (node (lf 34636696838159) (lf 7379454319987958022172) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 130852689133642) (lf 4228309023) (lf 4228309023)) (node (lf 1810593) (lf 135253084520516) (lf 1810593) (lf 1810593)) (lf 3522875)) (node (node (lf 101716168335525) (lf 9372080991117006307372) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435877294091) (lf 9395847180) (lf 43435877294091) (lf 43435877294091)) (lf 132507057660081) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p31355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266636286c30c41263607c827101f615d41de83a91482066413880f901f628fc36083b7076229440708147059626344cc80e71465263607580e91319294607c805504e203ec51f83df001600341e88a4787c22ab251fc5830afa12e42ba83bd0752290451f819894831b1c36286c1137726e42cc89ba947f015407189f58d8e1b044fa85990b3e28fc4f949f58d8e1b143608a930b3a27d451fc9f7145f005400549f787760edc6fb821284e31b1c36286c114a2294c1388599147d27462c183bd076e0504752898f81ba002a138c58704e2006c4b2c58307f1247e06d800a8a5f1b14361861e85930f3425f427185921b043628a530d8e29443618a550b0e160c1dd83b70b3627441388ab307f608542dd85b913ee29040de83cd145e189c3068ab484e31b043638a510d8a294c2cd89d10d862954138803d0076259448f81a108ce291c520852f0b72263c02b80c70dfe1b843da84250782376a4c7c6c10d8e29443618a550b720b24566805d131d291e36086c714a21b14529859b13a200ec48f803d12ca09c416485870afa3af421d83cd148e3a9c4fb805b131f3a8c4c74ea78d821b1c52886c514a6166c4e882c90d860eec1d882351d4e06f43134a478d861b0452a86c514a6291c30582c90d8e29441dd83b1159a2b3c2dd862713ee06f411a4ebd8d821b1c528846703421b0c52a8057018e1bfc37087290ea63af44c7807513ee16ec1af821c9d7b1b0c3608a550a620d840b94ebb87b63ae61e48eb79c0a1e72138c27104e6274401d891e9d6b0d6c3474eb3906220ba758c73d0f331f4c3cc4eaf8a1a130424842c98d821b1452986c714a21b0c2c385830b3228fc16484b58b9a187c1e683f2859312d436086c514a61b0c52a86c714a2166c4e883b70b9e0b247578a2e896b12d436086c714a21b145298599147e166c4e880e5053a1b1c36183bb076e173c2e681bd042a00d4005806d1ce512d636086c714a21b145298599147e1b0c75885cf0b9a12d41e68ea69067207c4194ea78d861b0452a86c51d4e294a25ac6c10d8e29443628a530b3627441db83b1096a2e1e0de82d08e4b1ba439244b58d821b1452986c314aa28bc3068b870b0615f425a8b7d148e127c57f4eb18d821b1c52886c514a6166451f85870b060fcc36386c30b9a1b0452886c514a6166451f83cd0c3d3abe3068b629d5b0f1c755c58f0f223aa641287e09d4f291c3058b629d4b160c1de83b70282003c0a24ea38afa0ef41d8817a9d430d3474fc0e105413a7602784129d3701540b64e998d8e1b0c2e64e97890a1b5600187c10ffa1b5274ac34d02c53a4e0148e638e821bb641286ec8e971d2c73183da9d230eec1d4801700260952747c0e31d1b01540054e8b856606ea744c6c10ac6162a743c6bd09de151c2b641518f6e1e1a0a6c151029a002a742c05300f52546044808712a12b2613a823282d313fc25c416782d200240b346078d8e11dc3034ac7958e2b241df4e83879a14ec21b4e818a6614d41e94e7f92aa02144af4e7d8f0a0e7a73dc5f30bc926ae2358450934326ac0448087134126ae4d58085141138be02980768fbf1ba43ef47139c5e1c4a3dbc6e310391d5e29785bf043e10943ab87dd0f6d39e641387129cef141432c4e7586920bcc1504e7384fa0da40de822e8edf06a40a18583077d1cae0ba82b70e56207c3b742c9837a0da41644e7186d209f41df413d835204f2577c3cd07f52bb65768aef077d2cfe59f8b3b077d39be5928b29077d393e2d68c8e95ef2bcc57b83be828706a40a147439c9e1d0a736ce4b0f7d1bf640986fc8eef20ec3bb4829902620a23fac8250fe939ae71a81cc8fc71f8c2c74e698e8e1c563fe87149ccf08fc5704e5f9cbe0f623d2c7d30f49396636386c51cb11b7e36f874a9ccb1d2c1ee8e638dbe1e9a367c6cf0f3e0f7237dc8270df539362218e4c9cc3073472fc7a50fa61d2272ec7670dae396e36a8002949f1b1c362859d0b3e293a72cc59d0b3e2a2a72bc4c71cab0f74729c4851ca31e7c727c8270f7939362d68e0a9c97204c3d64e498796391e3c886cb0d931b240014e21835e388239fc6df0e7d391624e8e43890639061e58e3f9c0a1eea71ec3b707620b2a6fdc0031bf606ea382c8250e0929162f085db148907460d781d09c77003c00547c38fa61f0a71cc58f09061f9c71bc7fd0f8138d62c78743104e1f8a719c485052638c63e187d30ed1074611f81d09c5f209c3b24e2d83d6073a709c1af05ba163c70982929c5703ac57f4e299bc61d92713c28f0eca1b3c3a181ce9c4b0b6c58b4e23895e187a710c2dd0525387e3f3858e9c3b1d8c70dc8250e6d386670b8e130b1d385e15582909bcb37943d64e15855a163c1488e138fce38463fe87669c1f03240068051015d28ae3188a2a9c1b1b1436182c10c41382e6f484168f631f4c3d846d3882a1eb436986d18da2000a6f4cde90f5938266f587aa9c0f1ea4702c8250f21380e0e88def9bde1d0a36dc58f0fd21b6636d86d9000537f62c787e90db61b646fe4e0181ba37fe009800a9bfb06bc0014dfb8e6e20943644df980a237de006800a9beb01440054df387ba37c63cf8def8d9e1b3636680029bdb1f8c6f5c8270f3d37a63698de78fca163a6f2c8130fc9378e41387429bc306bc5944ddf835e07426eec1b1051d376e2c3858307e5) (ReplayFast.packedGroup 6 0x1b04363817f076e0ec416382cb036608040de89fd0e560d7c15a49658d8a1b0c71142b58d821b1c08c89b9137625d413880fb02fe00c43628a930d86160c2ba85950c3e12bc26e8a8d02520ad21afc6c30d821b1c54a835f023226e40bf86c5152626ec4ba83210342015c35b81d314520e04131839f13fe1e12395c6c10d8e161c2c183fb0e5629a238fc81f0e3d046602980310232046e070800a8233014c01883b70752046c4b283090232002a4b2c59502fd046e0bf85950235054636186c10d8e2a543628a930b0615f41db83b1059612e40a8411b84e2014c018811b001520764ce853101ce05d452881328f0f1e1c1cf4489956a04bc57f411b8d821b143638a930b0615d4244862f151a046c07184e089131b0436389bb12ea160c2ba80db01c62c5c270881c82ff00c44d780310d821b1c4dd8975076e0ec45848053001625940bf848901c20b2a244c6c70d8a1b0c36085830aea0edc1d48e0d060a187c13880ff151a122426f417f8d8e1b1436186c1146a188436186c10d8e2a543628a930c1a05fa4b2c6c10d8e014c018800b0d862a543628a930dc628d4306896502ff03840bf496580a600c400586e31331207607f8a8c8dc70edc1d880e1058d087e07d827082a32a2410f8a34806705441cf40318dc600c4006801513f500c636086c50d8e2a4c2c383bd0776035c01980310e051b8e36086c7126e1b8c2ba800d07520ef40078199137200444dd897507760954514808515b22b5473389dd0b222b9a371c6e307760edc0ed82128dc71b8c2b4858712c91b8e36086c7126e27cc13789bb12ea007400380050d8a2a4c19084f50342015c3618a950d6e160c2ba83bd076e0ea4006800f002206644dc8a13018e1c04371871f103a04d44ee80fd01f618a454682710ca2137c182860b0c1a2a2451a8487052a05b2509c6c10d8e161c2ba845d08a22a024ffc6e10ea6086a4fdc5870b060eec1db821307f215a24eec6c70d82160c2ba83b7075213941868a8d01fe09c24ddcea512d626be06d899580a6002a3b8c83b0ee1263606d896b877a0edc2c181409043161c2be84368e4720843ee872282eb0d840ba47518c1a3ad2395c3eb148d05fe5ba8b33076e0ea458a830502fd1c0e36386c10e0616643a847038d8e1b043958a688dcb1b94381483390761cba3e4c8330f9124a631c88118eca1f0641388108edb08040e245bf835e389a15bc6c70d861b0415b85bf15291d462cf89f28e57166c4ed45bf8b7a27fa15bc6c70d820ada2b4c6c70d8a1b0454989f30b3e29a219ccb791c4a2cd215bc5b90b7e27f215ac62f162d087e3068e2a82ff0b6c1384147828e05fc74c89ba82ff051c74c86c10d8a29d43618a770d8e29cc1dd83b713f616642cd8a5d13ba085401d8929131a26547428ea2829337b42c741478d8a1b0453a86c714e6051c2cd89dc828f1b043628a750d8e29cc0a3859914b9051e3b3805703661b043618a770d8e29cc0a4801b007624a40d1827308ce031c37f86e10ea6051c51881bd13f616ec1af821e828f1b040a4803d12d600ec49486c514ea1b0c53b860d028d05263b38e990d821b1453a86c314ee1b1c53985870b0615f41de83bb076e0ec40a486090c1a182c5188a6f037a27ec2dd8ab3028a12e41658afd12d6014c072812f00f6002c588801301ad05263b3805703661b143608a750d8629dc2c38583077a0eec1db81491252035c028817f132a01f42988361037a28c418d82b501ce290215ac19f0e5505fe2c383bb077a035c040876700ae06cc74c86c10d8629dc3638a730d6e160c1db806f13f609b42dd835f15322acc10f87510eaa1bac372872f106a051457e868f12d604bc2b48b110306062c4d741498ece02dc0a481bd1d0905263608583077a0edc5188a41028f1b143608a7506361b0c53b835b0d8e29cc13981a30ece06cc35b83b7075213d40bf80e7132a014c0a386e10eda20bc15a828b02920e7c3c386e3103a194431487c1029a002c52c80db051a0c24138414985161b043618a770d6e0adc4d781490296296453883390a4a1a2a15bc6c1076e0ea41bd838106fe29645098271029a07547488304828f1b143608a7506361b0c53b835b0d8e29cc13981a30d6e1e141cf87c1029a002c52c814706f626ba0bfc6c50d8229d427a831b0d8629dc1ad86c714e6119c13981a30ece015c0d986b70aea0ef41d482b70eda1b8437f871d0f0a0314099839f010203e40bf8199135d1d9e74c83bb076208cc3b347c18b0e160c01a83f88ecf1b043628a750d8e29cc2cc8a5d0b3627743e089291d321b0c53b857d077a0ec44fd85bb159a016c3b347c18b0e0ef41dd803b01b11d9e0bd8994851f1d9c3e0828f0c5e120252ac7e10b1d294e2c78de50825294639488310e39200e3728802948305144b54a3f876e0ec4519c60905a126ee1dd83b1046126360b782170b76016c03f8acc8a5f09c407d86c70d8a1b044dd898d01f209c407f812d0b0615d41de83a9033214bc51f8e0d01c20a840ae8a41146613942484a418aea0ea41de819907be1b14360858307760edc324859509be08342578a47001a011251fc05501f209c436286c10b0615d451f86490b2a137c071800b001a2aa416d8aa0947f015451980e30016003400a8aa915420b7455c4a338d8e1b1436085830aea13845468599151d)) (q (ReplayFast.packedGroup 6 0x160c2be82c8817702fc05d80a90dc21f1c36186c10d8e2a5429880310d8a2a4c2c3857d07760ec4087843b07820f34544860b09e212940748975007a08cc0e1410f828e00c41dd83b1018e030c56640c780621b1c36083bb0762018408740c384660ada05fc0a90dc220bc36186c10d8e2a541b0853100621b1454986b70b0e15f453480bf1512182c34785b507a210ec0a383c3056e2df431381bd0ad102fe0d980a90dc220bc3a986c30d821b1c54a853100621b1454986b707760ec405f8569018628d43a880e70b6a25d4752898d00160154063810f846627f2061c0a90dc220bc36186c10d8e2a541b0853100621adc0de810f0c121a3c15b80c30ecd043e2c1857d097e030c1e740c78d861b043638a9506c200c42c383bd0776035449b805b04d6086a061c6c30d8e00c42c3857d0b9e10e205fc3bb076e0ec41d48af6817b1b1c36080b700b627f40de80431d4a011a05dc0a90dc21b0c36086c7152a1b1454980c30c12183451a80bd017e00c436086c70b0e0eec1de80d9126e1b0c54a8531033e02a43708729018618243628a930c1a28d405e817500ba1d9c05d8a890b062bba05ec6c70d8202ec544858707760ef401880d9126e1ed43618a950a62160c2be83b7017a051425f897507820f340a3805d08c6031c21240c38d8e1b0405486e101762a242c383bb077a00c406c8937105e1ca43618a9506c214c435b8583076e1a3c2da80c3028a25d40738a35017a0fec1e6814700ba031e15b8a9b037a00744f940bd8d821b1c1de83b70b0605144ba80e7146a161c1dd803101b224dc5348569017a06f402d89fc81871b04363858707760ef401880d9126e1b0c54a8531033e15f40ba805d0ece10ec1e680bf94d21b04363858707760ef401880d9126e160c1db8145153e007c4ba40bb8d821b1c2c383bb077a00c406c8937105e1f1c39486c3152a0d84298819f0d8a2a4c35b857d0c1613c434785b5017605d4252805d078210ec3b340bb8d8e1b042c183bd076e03a405d40bd8d821b1c2c383bb077a00c406c89370b060edc54d801f017705144ba40a98d861b043638a9506c2067c01886c51526161c2c183bd07761c7405d8a35015225d427a8321026a04cc00d80e901b22a2449b801d003e27cc53480bd036606f44fe805b07f609ac1e083cd028e118c3ab40bd87760edc10a40a98b060ef41db814100621b0436286c71526161c1de83bb015224dc0a880d881531b0436286c7152602fc54680a9063e030c4f940a98d821b1c05d8a35017e2a343c2819f0d861b043638a9506c21adc40d80bd073e1f5c75283b70d821b143638a9309de1adc1d880a90016274408782cb0c121942054c6c10d8a1b1c54984ef0d862a54298819f0d6e161c2ba80c71372153c1c0856d1452117454080a908a1031e36386c1022609c41bb815914b5030e1de83b70b06051475286c10d8a1b1c54984ef0fae1b0c54a8531033e1adc01e8a6908ca15b4743854f152226e4086815b001502fe36086c70f0a1b0c54a8361033e1b1454986b7022a045c4dc8271062e0dfc1cf86c10d8e02ec51a86c51526160c1de83b7028a02f40a88936817b00c436386c104de09ac4f98e7313f902ee3c287310e3a1b0c36086c7152a0d840cf80310d8a2a4c35b8587077a0eec18d811912ea02f42b584ef09e62a34534896b022a045c4dc827106fe0e7c0c4808101aa24dc05f86c70d82160c1db839b04de02ec4f98189007a26e408a8142817f1b0436386c5152602f42798a6909de2a342b5871d023225d418d87850e621b0c54a8361033e00c435b8abd022a045c4dc827106fe0e7c0c4826f017e27cc01e8a9a817b1b0436386c515261c7408c897505461bfc0cf8583077a0edc0a780ed028a2a2400d80bd02a224dc0bf80c3018d05fe01886c70d82118c232876714d20f3441040c3803600c436386c107760ec41d4826f04d6099c4f989fd145200f4534822f08ca1db4061808104a9054601b80390e0502f61de83b70d821b1c3628a930e3a04644ba858302820c6c3618a950c1a1adc40d86510f0a1cc41b0819f0062161c1dd80bd151a045408b89b904e20dfc0c0839f010202ec0a840bd8fae1cc436186c10d8e2a54298819f00621b1454986b70b0e0ef41dd862f04e2044c4dc854f0ada060c04080bd02a3035449b410f8d821b14363810f1525053e36086c50d8e2a4c3618a950c1a0a8c4cc8afe821f04440878a8d0c5e09c208cc31b033e13d4073813280631b0c36086c7152a1b145498057137625d40d084f50642087c51a8151103a054436086c7023226e401889bb12ea0684029814d02fe002c52d882d029e0dec3758a910e5e152c0c2417f8d861b043638a950d8a2a4c10f8a350c1a0d6c01886b700a605340058a5b029e2a4429286670d15054636186c10d8e1b1410f8031137625d40bf80530016038c310815082ff1b1c36089bb12ea04644dc80fd151a03e40bf80310b0615d42ca835f09c1087e01882b5043e38343718994843f0ad436086c7023226e401889bb12ea1cac029800b01ba0a5c10f8b148e570ad436086c700621b0c54a86c51526160c2be860b151212e41afc0e513290ad61af85870ad2160c1fc872b06be00c44dd83b7076200fc71e82c706be05fc01883b70752070c035800b0b2a0ad406d83088e570d7c6ed856886bf) (ReplayFast.packedGroup 6 0x1b2c19cc6b716020ce416f8b2a8e531e941ee470393d2396453246ff9602132459846e18d8e1b1437046eb8b36167450746e9825e255a373ca27138a167c50646e381b6062c09540318d8a1b040188a8f0b3627ba370ca231386166c51046d7842600d4005468b8d8e1b143458a4f1476166c51e46cb802604aa35bc33905ba0b8c585468b8d8e1b144e689cf0b322722305c1470b0e160c06383f88ad338d40e744b58d8e1b1436186c10b0e160c5708b71169a182c5af85690b2a118c5b484410d4600c454185f30b3219345ac8a63096a2d8a2b4cb5f169a051c36386c50b0e15d41dd83b707620ea47378257089e1104278827101c227dc24485690ad509c658486c707760edc1d883a9167e045416d8271148a2802305c5930b22051c30580e113ee37fc5b483bb07520edc1d88e6f0d8e1b142c185751612139418682e3099e189e52489cb0b36292a305c59116d20eec1d483b70762164c7378b71069e2cfc18382dd0c4e004c305462784e22da436185830aea2c2427284cf146e198c52645698ad2176c4f08a7f0b3e297a306c9e113c616644ea45e78d46179a305c0db028e002a2ddc4cf05be290a18bc6c50d820c5a2b5c6c70d8a286c50c8599141115a636286c10e062a0a297ca7d0bb629e218bc3170a5e18b43158a028a5f1b04362831704e218bc51244f18026062c05a44ef904e1fe2270c59913d513363f5858e8913051c2c385831bee0fe2231c5870aea164c22744558b0e15d421d845488bb2454492809111f50fee0d78e6a828f1b1c36185870aea051c5ac85cd08322d341fd8b5f0b6201545708455088e3a743d688130fca11745b884630d462da42ca8de10b1d118e36088b90b1d117636186c10cfa058433d4147828e0fee02a843a828f014c5af83bb076216d41198ac30b0e15f42ba8b4d0872107c1fd844f028e1b1c3618a6b0bb227e42dd8a6c8877161c2ba8451073510965048a630bb6297a1fdc44116bd0fde2248b5e87eb2684490439b8d8e1b041dd83a90bde164c12a435f84fe03521adc5590d690c5e5028a2b14450b2617a82a10716048215bc47b050e035a15ac3f50b020fda147c46908a109be23885350b15099e23c80d4846b187429e869a82f7069c0bd421f84fe08ca10dc3bf057208ba0c1c12b024a003c196814483030394248417f86c21a3208bc117064e03320bac56f0ae610e20a7c0130155039e1d7857f077a19dc34e40cd89fa0502063c00f131d031600680cd040e010a061c74b039d03060718994817f09cc23380c4817b14c41b0868f02e202ee41b87dd0e5902a6374873480631b1c360857d077a0ec401880a902f62672054c0310d821b1c2c383bd07760edc1d883a9015203e405d80d90ede24dc4ba80bd028e017454d812f157502f636086c50d8e2a4c1dd83a907620edc05480f901761dbc4ba8587077a00c406c89370d862a5405e80bf0c1618345448a351d0629a42b4801f1536016c5c389fc817f02f436086c707760ea41d883b7015203e405d876f091225d205ec587006215f421b84390b6a1b0436286c715260eec1d483b1076e02a407c80bb0ede25d419084f5077a036449b86c3152a0d84298819f0d6e160c2ba860912ca1a3c41786e10fae206c328862909c22a3426584cd15962ac4060856c817702a407c86c30d821b1c54a83610a6200c43628a930d6e161c2be83b70752006c05d8a89017e25d427a8321029e02f430480c30ece3a0c21c8a690b6a14bc347882f0e061b8440d86510c52076418640c3833e1b0c36086c7152a14c41b080c302e600c41dd83b100c227f411986c70d8610642e640bd833e1b0c36086c7152a14c41b080c302e602f40638146817b1b0c36086c7152a14c41b0801b01762a2405f89750d8a2a4c27a8321029e160c2be84b901ce28d41db83b10596039425f82d1033e030c0b980310b0e0ef41dd83cd017a24dc06a8151801a3a32061c6c10d8e006c05d8a89017e25d43618a950a620d843628a9309ea0c840a780e7146a02a407c80310d6e161c2c1857d0aea0ef41db83b107521cb4373883702a2182425c84bf059603940618767079a10e453485b50a5e1a3414a8a5b0cce2a442438a8d01fa26e40cc815b13e9030e0188419018605d4063ce99018d05d620c8e991599030e1d88031077616d406141518e5a1b9c41b87290dc2206c36086c7003602ec54480bf12ea1b0c54a853106c21b1454984f50642053c0738a350062232435b85870afa0eec1db83b107521944345868f0b6a16ac2c784390fc21f9c0a386cb0dae0adc3c88235037a27cc2cf83c902a22b3c5638e0d095e2b141478aca82a300c42be85870b6a10e40638146829f067c0a740bb8d821b143638a930d862a5405480f906c214c42c183bd076e02ec278819f064203a40a7c13714a205c208cc0e3001504561db83a9060a165418440bf815203e44b540bb828225d2054c6c30d821b1c54a83610a621b1454986b7076e0ec405486e1105e02ec05f85b50ea21a3c5198a34817f00c456180bf0d821b1c01883b1077602ec11a89fd04322c8205fc6c10d8e02ec05486e1105e1b0c54a83610a621b1454986b70ea21a3c51f8a3481771b0c36380bb017e1732087c0e5001502fe36386c10d862a543628a9306c202a4370882f0a621adc05d85b50d1e182c5448609017e))) (q (q (ReplayFast.packedGroup 6 0x6de0d681b6837306b40dc4137834204da099c1a1026504d60d081348d1f1aec34746898d761a22346c6bb0d1917de35f85f68eb71e3c3bf47598f1e1d62399c7dd0e65000e3c080028eaf1e043b547198f021c62387c7810e1d1be63c086f88deb1e0437a47178fa61c5a386c7d30e191bce3e986f28eab20143af4753900a1d523a7c81f0f951cde40f87748e6320c43e7472f90621de2385c83b0f991c0e3fe880a8dff1ff438546f790261fda377c8130ded1bae41387ee8dcf209c37746e3904a201a370c8250fd9163e3f4858e8adb1f6c2b646dd8fb215b236bc7d70ad91b2e3ea856c873f1e2c1cf46c38f120e7a001c6dd000506160ce8184830f06740c346c18362385a148c1b10521073e0d781ce839b06bc0e64189833a0622147c557051d0d6e360835a846b1b0c11a46c58d8a39da1afc1ab06bd099e0d58266819b06a406640bf834602fa363c1ad1d1503660d580d881a706ac06940d78356035a06ac1ab01a906660d281988c0b1b1c30246038d8e180a300c6c70c0105160d48144827f06a409f41418352050234fc6c30d3d196e362865a8d6b1b0435a46598d8a196232bc6c50cad195636286548ca71b1432946b38d821aca358c6c10d611a76361869c8d371b0c34d46998d861a6215bc1ab056d045e0d481168d17207c3a745e78d0619fa2c3c39f0ada1f7c3c645838f060e7a2bec39f0f1e1e322bac18b015915ae02880c900f514be06d818b1d3513c60d78e2c88b316cc2d58d8488ab0324055445380aa13c219cc4c70671097e22c857308a5096612c83a504bd10ee0278e4c87ef16bc2f343bd90761d6a1ddcdeb0e710ec60d780c2875306c471943398a1e3952138c0170d15076e6f58764828f37c41ec4115835a1cda01ac4cf07b900c619c8271028e00c40ed8118806300d401880810b0e15d41dd83b107520954371834f077a10ec08a84570d960fdc36186c1140e287c50e8a010cc614bc59b443b8062020421d43bd877a0ce21dbc9a9010e247201ac33904e2051c072803503b6002a01ac0350e5e00c401a86cb0aea161c040845707520eec12e827101ca0ce40a383b70dae15aa1cdc9b5010a24b201ac27101ca0ce40188081028e160c2be857507760edc2c985910e06083410984e51c1a12340058035097e0f3c147839a867311542ba8587006202042c9845704e2038c37083f706711b8e13886c30d82147c33d445587760ea4018808104aa161c2ba845508ae1b2c1fb86ea88ab11542c88b6888ab18a4018808108aa0e6c2cb44558062020422a46e1828e161c2c183f90d6f004400546278c9a18da19cc6c70672189c2cf859b14bd189e36386c514fe1674530460d87ba18dc3d1860b8ffa2052270c88d0b3a22ba0ddc1ad03750c5e3fe882a84e30c5c2ca84e107760c5c2c983a90062020412d85830aea165426e858708ae0fdc2ca85930d8e1b143608a7914fa29ec1388b8b0c5a166c52181d913bd0c5e01883170b221b2c04083a90776097430586e701b61bfc38186c50dc50ce636386c50c190c5e30580310102160c2ba83bb076e0ea426e830706720974365831716d10ce619c84e18ea62da219cc60b006202041dd83a904aa0edc18385830aea137437084e104260ce41dec0db0e050ce61d483b7060e020436386c5077a15d419c81991492292c35b8599007628e2270c3a9076e0c1c27086270672036c37f46278d8e1b143134703828e0eec1db8e3b04251bfe0a385870b0638ec1fc46e18d8e1b0418b85ef166a10f43ab460b8b0615d430585910dc2137c38186ff0e5f0fdc01846ff80621b2c04083a9077609742ba858708ae1bae36386c51432286c2cd89be8dc300c430585910d9602041d483bb04ba15d42c384570d8a1b041de864905a60bf40cc86e10dfe1bac36386c51432286c2cc87308dd7112439746e181021b1c36283bd0b0e0eec50a8a211446269404389190dc2166406b803b1415182e3058b688dc71b8c37589c70b3226f23abc1af0d8e1b145108a2307ba166c73046cb965208fc5af460b8b0615d426e86cb0c161c0c2708753898e2d4a381c14707760edc063821289c31b1427087568d97160c2ba84dd076e0ea418686cb0d8a1e1470687030ede1d4c5b147038b0615f425c86c507760edc1d883a916622ccc3818aec8f0b0eec36386c5076e08343138b290edf0b8c58446b7923a02144d444e18d8a1adc72c84e0852706c41494767904e1e7c1ec47578d6e299c2cd89d68e6f06ec2c78ea90e6d1d4e3268a4a8ea30f742f2874b8e5a1e8239ace651bbd1cc672f8dde8e5f2e142648b128e5b204c3fd472b9bc61e4a373c6c50d82160c2ba872a8dc71b1c36286e68a5f2dec16d8b18896b004c3714489848a118e39987dd0ec109c636386c10a5e2852018c4b515c209c42ca8b690b262d7c00a86c10d8619ec33e81470b0615d40ae851f08c62d4c26e80b5098e077401842718d821b0c1dd83a9076e0ec47378b4d0cfa0d340a385870aea12242c8825716be113c22084f104e1122636086c30cfa0d34244472b822a137c3244031802a051c36280b503ae00c439585d9148618b453d472b8d8e1b14545862d14911c0e250864d15091b2e26384cf161d1ade36387028d170be409544898d821b0c33d867d028e160c2ba83b707520c1c0ae815f0a3e12244fb84dd0d16) (ReplayFast.packedGroup 6 0xebc1dc83a7035206b414780050012376c56a8af7163a2c146068aa5025e20fc02a805315ba02e45604ddb835e2c92147c0e10356069c6ed8ac100f2002c1dc81af074e0ed41d78e6f035a2c746068aa515ee06ac0d281a70352005400b8add160a04bc41f8851010e217c14781649bb70ee40d783a7076a0ebc73781ad163a30345528af7035606a40058015002e2b746ed8b04981b06ac0d480111819376e09780b9107d2b560d281a915a93036100803e97171f142404b87899239525c2c3b5075e0ee41d38b3e96fb0d3c0b14b7b86da171c11a83d28a83173c2e8836d0a821a6a5bcc3e10b4a0f645bac7a50fe12dc62e985cf16d311cc3024b6388ee18025afc10b07ba1c6638c87a696b3003c4d74b539bc637ac1ed862f039d2d36160829a94fb06bc16d8a7c966f13ec32c4b3581be136c2464b338abe0e4c32286b096630a1c06c4aa983de169c55481ce965713e42838126825314240a04125824a001c0944b2988620f3a51cc5350a76123a4eec07d00f209fc06b4031806228e24dac03113691fde01889dc8ebf00c43fb426f806209ba10dc0310435162e018875e877f00c42c542cf80620efa166c2cf07560b32590c4c707ad2c660088ab1040201cc0214b1780961b6258ac79910192c4e30c848316231f0c4064b0f83761f5c2414b0b87923ac40dc4a3f8b4a28fc2e14b0983c60712352c3850d492bbe57783ca96031f8c37589b895ff038c28f816495fb03240204aef835a3aaa2b4c1af0ad12bb60f781cc818706bc26782e301852b9e16d8ddc8aeb01542ba4ae18df6025a56cc7f50f512b5617c8120959f386c0dc4acd9bd2103a545c49d079118ce54586329597387c563ce111bb92a0e4468a82958b106403e4ac3801a3a3a55ec5ad14a51d9e22187671d392aee24983c89573004410080448c671a8c31949d793ae171255ac1d303852ace0f581cc956308040e14aad856606e2554c6df0fe52a8616982a30539286e0f18a1a953f06b45494a9b903a0f7254cc64d0c652a563d283d8822308fc0e640cd82220332549ceab07912a4675986d6951f06c42c74a8d8a1e1212545c60b1c3d019e025806695131ce4542cde3039d2a0e3f18a818dd6169a53ecdef039d1d9e3b387aa94f70f6453cc6f50f4d29de070834e94eb0fe41e74a7382c2002a538c3e1139929be75b83d8939b0f644e6879c94db0f84756432986521962535c03d06620512534c5f313ae170a533c51f01c6123a532c64d0b45298e13c80d894c311042094a5f898e0f720edc1db1bb9297619183088df31be43d94a5b89fa051252cceb31cf929462658480949f17cc2d0862b0bc5278620d89e0949b124c286848e94971bbc3684a4985ba073a523c2e3039d29162608a4389261232520c51f01c6124251fc217105d28f61d683b3059528ee16f829294730da413a83be946f1a0c51449e98d0219f429b89e8946b19342d34a338c3a19fa518c49d0c3128ae16e8ddc9453193430a4a2789ba048a512c41f08363032511c49d1901288615e8804943f140c0a04a1b8546071250ac2dd138b073c0f189c49427182c3a349c5938a0712507c2d3039d2676265899c9417131c1ed4a099c961052503c32b04252816160829c94070a040e14a01858607124ffc47506bd27f625187ac93f710641e949f789820f724fac3df07a127ce07282a093df157c35a49eb8cfe19f41c9835a93d30db434f4915883224523c5c0e5053d122e221878a861f122c26087e686170c3c1d1830a8f171e2c1ec49e385c6133c31b49e1882a143424784930795277e0f781ce93bb144c28c858a93af1fd452a49d58a7a19fa4e8c4af07a5273e0658076939b38141e349cb9c8e0f1a4e4c4430e51271e0bb8162938b0a8c6ee49c3882e39b424149bd8f4a0f6a4ddc6a10c7126e62f985a4936b05940d381790b1526a62508480934b0b7c49b499d85c6042a4ccc1e9036d05260a4898f88820f721cfc733073d2636286852e92eb182c3ba496b9c12105a3c7c78f102d1df6399877c92cb05241ed4957883220c24a8c72f1cf924de1558ddc925b0f7c490c49307a1247631b859f039d24661ef880707a12456286841490770f841ed483787d60f6a418c49307a520be0f181c29057193430b48278f1e163a412c443082638241ee4821879e0f4c1ef8493103f0f6c40ece510901206e09781090e2a396a40ac6d910271da46ee480b8316053a403c493090120161a1829e8fef0d143fb47fd858607fc0e247fb9bba03ac24047f9855a37723fbc34b077d1fbe2a2837302f51fb630b87eb8dc61d8a217c42f07a51fa62218df28fcf0f441ef83da8fcb04bc07747e18546188a3efc3e307b51f7620d849f07951f6e0fa81b68fb30b4c75047d78f861cf23eac3710d3d019e05c86d10dde019a3e9ce1d03751f3e06e82f905411f3617c8ea08f970b043cf47c78eaa1b0a3dac64d0942185a3d6c41b07951e7e1a6879181c20a7a3c7c7c309011e3602a80db1bfd1e2e209878987be10641e747859bd60f6a389cddd0e2604223c1c41f08251e0620d83c68eff0374150477988860f722b6c5f7100615b23bac639090a1a84286868084370da410d476f8362385205ec19f01791dae4a88e7e85930374164417f8d7605fa3afc32b1ce105ce0cf817282e3067c0b846a58d721a92328c6bd0ca1)) (q (ReplayFast.packedGroup 6 0x9040d88bc307d608ec7538d6d1cd6359c22088b5110a166c45b832f03890e0e0d88bc307d608ec7538d6d07063a2c62342419d8e09040e98696870706c47538d6d17860fac11d82e59d1622aa11dc1b1047635ac21e8ea71ada2f0c04483d90f3a1e8438286e10fea1cb4763808103622cf459c8e6b035e16344dc85f31cf6078c0fc81f70bc616841c1864b0b2a090c6b883bd0c9a160c6b781c3038a085c15185c1190e1a0c1b0861f092603da11dcea71d8e39ac11d846d0c0a07f4501423b83622f0c1f5843d07b21e743d08e770dda392c345823b03623a9c6b68bc30112020476381af056a22b445785f50b36220c015824106420dd412788910bb6090c458875d07260e6439b889f10ea03ec172423b836210f41ec879d0dc239ac7538d6d1d8e022400a828f0c960ad42d385a103c6070c0e28223065e0b3c127889103c2176c11d88b08d1710f422b83cf07a611ac27f83f88ac700c40e14457800206c42c68e70863f39ac0d88241038607141118323167d09067638e6b036207f40ff8b3e8477158c1c985950d690226763859301110756376802881a713242404089836230c47638e6b1ada112404481d5047609041af8ab101a5090623c846f115508ee1ef8ec71cd606c41f583e11786359455889ff079d07567638e6b036207541ef83eb07c22f0c6b28b19079d07567358ec7016e06c46188d6d089200041ec879d0f421bb437087f50dfa025c11d824103aa08ac55881c31786078c01441d5836235ac7358d6d167a2ce40d681af0b1a17cc4dc8a3f0b42078c20c831f0386085c110806f00d61704301886d115a0d8423c878713ba1a2c00d81fa811306c47638e6b03aa2f0c10081c3036230c46b684491d8e07545e180111cd60224100804307be0f643d0872d0b1a08ac1108d6b0c06311c2f98e7b109611ac11b84570aca21020eace6b011206c46188d6d08923b1c0008847046e0fac1ec8ab50f3a1e840028007002e075438286fd199a02640be81c3038a0884151825b0712058c0b787e5190d2ad611b81b1186235b42248e6b000216341ec879d0f421bb437e872d0132179455a822b0be635aa55ace6b1d8e2ad473581c302fa06c40f1802b025a383473f8ccc9c1b036c0904847803602240d88c311ada112473580010b1a0fac1ec879d0f421b8472588471c1a333471581e3137216946b585f104561744738c4191cf938ae7358ec7036207840e182ef05fe089c1108b3e9c1b06c41f583d90f3a1b847358d6d1d8e38346b585f31372078c0f081c30b2a0b4c1108d711c56180c00e884a9c1b1e743768e6b036208ac73881c2908f06c461880891cd635b4224800504be22ac15a8c470862211a623c1b11ada35ac5b18c46909311b43004847845601ea044c1b1186235b42248bfb108e02245e180b9109211ac22b857107f102267358ec7036230c45fd88470022080401f812d1ada11241ef83d90f421cb43ce86e3038a2ac4748832d1c1a07842ca82d31ae238ac666811304be0222715c4cf1c55383615181b1051e3b1c11b8ac900620e241cb85951ae20fdc6b9867d0d221a0c5148d6e908f3b1c73581b1108e2f0c00882010085211e05c83eb108d36c60088db11bff0cb40e24db1807e099c55c474d85ca1dc43a64c45988a11242218db0988f17cc45a49cd88de036244bc011007d224e1f189cc90f702e46ff887790963834445484587d604bc42e4843817220fc42380231085210644b808510f50226422887701122102422c893108a02444244893810a02244494c45988e11046224ec7836206bc69748b987c222c22eec5dd1172225c2f088b49173176c2ec88929137156433c86b08bbb22e446485dd11353b16282850107a13b0e2aa83bf09f213dc1e84cc381b6330a712c5551c493b0623a80d88b8717cc2e14871883a0f1a044c089010e21c24e1c50f13853afe28784829d7b150c0bd4eb58a7e05ea758c1c70656070a588cb1110553ab610481c49d5313dc2724ea7836206bc752c5931a5d3a8e23b86049d330db45b84e91840220ba34bc1b1035e34bc2c98d6d0d2e06c4745c4411acd3a1e37a80288d2f39ac34b882e9d071e7437089b88d2f3a1c0d886971d0635aa743c1b1035e34bc735820107d62f0a741c3d9036206bc69781e30f3a1b844dc85931ad939fe0978c86905f070c1b481c48d2f20bc73582290d2e07041b685ce8d2f1a5c0d881af03ae34ba73bce6b045239dc2e74e7d8826359a73bce6b045239ce1b681c68d2f20bc0d88e6b035e34bc1148ab117860fac1ec879d0dda1b8473981e103c616542d385cf1ae21a5c3268d6e9ce706c47358229035e34bc5588bc3002e070c6668e7183c63934643482f836239ac0d78d2f04522ac45e185f107d60f643ce86e1105e1692736c7530ef539ae0d681b119fd13ee27d865a8deb1bd43cd4e6787c60f1a318c8a7118618c44664e618c5a227a452c8a5119218b44634e59802208140f04e4d825e00aa723c64d16ea169a70ec50f1c3929ae2838a6a9c7b09fc1674e3387c20f22716c371059d38ae1ee8e278e320422712c4f904dd388e22384169c3b105c73684849c2f223c2cd88cc9c2b14d421b4e0d803a21926ffc8430b3621326f6c3251bc937a61c8811f0ac206626f2c27d06ca0b3a6f0c4a30791376e23b83f8851f06c459d83b50356) (q (ReplayFast.packedGroup 6 0xa787c73d03713c3620d840e9e1707ac7834f098a02194a783c2e3039e284c3134f058dda1e741ed4f0387c20f2475b8a0a9e030f84537ca6f07913bfe1f08eee95cf39e408444bd85562b9a25dc4bd0af212ea77ec72b07913bee2d6841b15dd3be62d98c408dab100420286d49c8b106c7224ef78a1e16cc71c4ef583d60f845854ef38dee1e52245c04f09152b2e0d88aca8efb16a43be46338b5e18ca2b6c1a30ad93a5e0d88e968fd3013c3f44e19835a3862566c06d15992c062d48b00936b014c4da4db1840236c276dc1ad0db12096027882489cf11a42354273864a139a05ec6bb017908462338272841f08441d9820e870713d41c14ad581ba2b520bfc53102fd3b4e06e8eda9cd70e34769436f86de39aa30dc5010c350dfe1cc837e966311ec5984ef181ca1232094c3330251226e1c6889a96a72d4c2d34eef893a207650584c710393bb61f683c89dd7002c02080db1dd30cc40a040d588de0352773c53d0d3911ae23583ce9dcb112411f87349dc7037414e4ee1894238e276fc4cf07b53b7639687449db70bf414e4ed984ea095276bc32d05953b5611581c29da719e42ac86b283a7074c12b468f8a621a3a768c5910c093b3e71481ce90731b8c30c475b8eb620e2766c3b9074e09542c9825a84e709cc2fb456d84e6119c2b64ecb8d4618e2764c4c715351ede2d587b69d8f06940d381668e9f3acc34646a58aa61a92268c6dd0e9e1342372c6e50d853ae61a1873706da0a6a753c32306193a5626389a89d1738ac3d383d88dab1b542414e7f81c20d0414f4979833e068c0ce88e3007225e273ec1a1033a1324082496587c2259273bc32d1ce3140c0a24e6b80ea3af230dc32f0c36196a72ec27f01b138fe25884b3077d38ae0d78002961f16c40278b0e9bff0d7c237847b0bdd37b675c83d6988f1a4433f4b858a6a10e25bdc6eb0e712cfe115868b08622c662e88b7b0ba52c3e2238e0a95e714d41e884711d852b3603980750156001c0b14ab5870e071c6f681c495070f1c1fe83d894d3129c1e849ff893e120a3e9c6ff0e751df66f383a98e5a39ea1bdc37b067e1df40c340e78a1a15fc2bb80e708fa148442087870092069c0d289dd0fa601240d381ab00f210c420c81a50f1a2d245ab8b3b160a16b41d48007015a10f420787af1c6e132424243a9834e1e3458281a502c637d419a801507522c924eec0e11d291f4e0d581a7009201dc02481a7034a27fc10b822b0fa6058c07089dc8fa701244ff822b042e0cd41a68b85076a0ebc1dc83a7163a1f4c1548af693bb2e145a18b1d13ba2bca4ffc5890afe10d44ff4a618d9e1ef2501c219036d27fe0d581a700f1277624f82a9161d275e16081c4842b06ac0d48215008126c62d48a6892ab06ac0d283b9074e02c4056801504ad22b626e8124915706940d4895501fe26c244fc0b115b9220e00980ac90db06940d4801701b60c0c09043a989920b6c1d442158b0a06ac2c481a907e60854023484b87be0102423c1ab034e01da073c0e710832d240278adc8fa71f4c14840e781ce06ac0d3804900f21e1a073c0e70f0e03045a840e781ce1e1e560804d1691039e00a800d0f0e039c3f2c4311685039e0248007034e06940b181ab00ee039c3f248338b662b323f2c5890afe10d410b8419034a069c1d783b9074e01245a88b4904622d5c57f85ad069e2db43f28b61095e1fd616086248fcb00043dbc68513ad1e1e20c81ab034e16242bf8049078210d421b8077042e08ac393c7270e7a1e641e383e315491c9e1da83af07720e9c58e8e6f13322a920b8c171030a20cc3934215876a0ee410a801104190e162a98385030d1c063db87008ebb3974149474d8f2e0f2239bc3430cf91a5e1f6864d079207ec2d3468b8456071a059c3e3018502c60588005016514be02a818b0a5e036c2fac1630a7314e40bd45c1807e011423c835e89cf0c8c0e244e388920f841ec446d8b62298222bc4e70ae2138a22ac4f909b90e0e190865086ff159c0cc431f801e04aa113c22904460b3a110c221044e0b3a188c49d09020b9671f83c884770e4c2af86450d6908d61b6823483f71e643f840899d8e39ac0448015047608040fd859314060906751860508f6010a0fdc1b11cd63b1c11d82010112005412081fb049e07842c9859505a60e4c17f83871ada35c42ee8ccd087a133c01a860d0f4619343058d6f0c721a8c6b986910cf907ee1208e6b04763b1c55882230402071474881b10036022400a81ad035e163418f8b3f1cb2164c18887fd065a0cbc6b685951ade00fc55c8d710c9a028c1ef88c71506229c433887d0bea07ec1bf80fb0e9909067358ec704760804044801505ca09041d283b3049207842ca878d061109067358ec70476080404480150482093c0e181e104660e44028845485cb39ac7638e91047509067358ec704760804044801503622cfc5588233019237fc01f423b83622f0c1f5823b1d4e35b4172824107063a9c7638089002a39ac75183a5075a07f413d831f03c109060d88bc307d608ec7538d6d1d8e022400a82410bba359c22088ab07b20ad43d08e4b08ae0f4c27f846d07f20e6423c80b288db06c47538d6d17860fac11d82410bba3b1c2ca86b51ace15cc2b8844107f222aa120c0891d8e39ac147824f04920904236882f059d11b67638089049e) (ReplayFast.packedGroup 6 0x3d4482b45df8bbe18e282bc669192d415616d89c49fff0a341494e31833e38c2146c2a3051a3ffa718c1a101e119b62638e311c4119a63368669093e03840448ef71f75414e0e281c703fe088235cc19d0342040a336cf510cd119ae35c86bb0ce119a67e88fb90cd6164c26480e10112165433685af19660b7c334466d899210246528ca905be4052335c66d0cd631d2494c3df1e9919ae26482db1252164464a86698cd21ef43e287c10eae18e4335829292531324070808912c919b626480e1011225942d78c908cd3132c242866d0cd224a41495051898e120262ecc5d0b6231527fbc595192919ce708831705223fdc3394f259c563c92827ce051c653956264850f08823952826c4410671412e34885cc8cdf1a8c3375049893e1f143cd84cd13fe411e20083ca9b7316c42d98db8a08b386c18a50438832174a820c28301ad40fe3488c470cfa2dc481ec3a506b540ee0d78cc0a07316c466b50378b6235b281ac5b319b940963108ead204940ce251882aa0631a2c76a85bf8546078c2df502f8b623642816c0db19dd40ae06d8cdaa0530e6435a50158b5e4052803c691200e311a813c6910c49409628086589c8339044ff5023825e0422810c0db1991407e3e18a8ca03716bc5e94f89a0363e22694cf951bb91d0638287409a3b34742d98d28a03b360c2d98d96a03706c436c50199b1a16bc6c34f7d88b2367a3aec1b10eb933d61518f7d0c4533c63cc8eec99d733c42d985af19d533c667885b119e9405e66b85b11f7500ce01986509ecf3d9c0dc4ac7958e3e12663c0db198d28fe2d48a3e8fc3192c3f050159c3e404e3058ecaa023013c6144a3f8be628fa807c0db197140367168620a017036c66b500981c235c27ffcb09039d38d60d88e351ffd401e33d9005871a1ad2801c04f186d400616281c69fff0b6c5658a1b039d3ff61978b369ff704bc5e44ff98b5a36327fbc68305461892701c2db1c051d8e3b18ff58dc620aa6f7c1ad03d637ba7e3c0e11f8d3da60708f689fe7038c6694ff183d63e127f7c43d0bc93fb637585a4902b0b6c40a4fcb86c60b2a1d4cfcb047e16a41d487448ebb0b6c3ae4feb855a2b2a219c42b08653b762d48edc9fd316c42664fe7825e03d27f2c3ed1c993f8e2d88da09fbb3f746c24faf8b5a3eba7f0c1f51f0937be6f781109fbf2ab46434eeb9dd6010a3cac79507953f762d88d989fb706b436d4fd98b62163a7ebc749039d3f561b8867c9fa716b46454fd181c2321a7e7c1ad18d91e3e3c786269f9b132c4134fcb85b607427e4c2df1d9532fe1f5812f03de00aa65dccbf01be039465d4b638942120a301c60316c60a1c14280429f8f036c6704cdf81c2036c66f4fc5888625ac3bc4fc3835a102276ec5f31db91026264858f0f4a1f0c7a9848508121b6a7e0cc5f01be32327dfccd71f7b164466d4fbb81b633427dcc0db18bd3ede66c80df1b253ed666780df1aed3ece35f86bd0b453ec620384849f5f16a46c346158d761af430a4a938362127c5494fad893e209a7d5c19f034203ba7d4c0df19a91d6e3ad833e9be337c47a64c6381b6318a7d3c7b308d93e963d28f4c9f4712742518c8c9f430aa46454d1383c629f265fcd1301ba32fa7cec12d1f39338e06d80e119c527de21e89f69f3f3dc40f587411c363e127cec3df00893e6e0718c8c9f331a9c3404f9781c2036c6664e519e9a39440694f958e0a1d8a7c9c03f04ce01127c8c4a101a53e3e15582a9192538a624e8e328df734dc10c8bf4897b12f47148f70812b1bec04a4f8d81c235a27c5c64d099e0b7c3064f898ed20a42544ca891f093e1e3a48dde9f0b0aa40dc4f8385520b6c7c0c1e91eff2a240dc4f7d8c96169a7bdc50d0bcf179c30c4f7983d606e27b8c1eb1ee12676734899c9eef032401f4f75819201da7b9c1e314913dc616d81ce862b0a8c0dc4137820a042c18a81369ca713247298f4c9edf04b407a4f6d81b6319a4dcc1eb13713dae6b585a91ad93da606d8cba9d073a0c1ec4f678fa603d27b2c2ad01e93c3e76d8f0e9ec71f5c5564f6187c637827afc73f15593ba606480071dd13d561f183d894f70fac53d8f549ebb106c5384ee995fa3ba40214f5b9e9600fa7acc1f51e873d547a18aac9eaf0f8c5374edd8bca3b7455946f5825e0fb477686f500553d561f581f51c993d4e26483dc94c3132453080d29413127424f8c928f2b28243ca4f51893e3d3e1f083c91d6e3d3626483da9e9704f40a08507008510ce21983be9d5716b47554b15962a185a7a4c32f0cb505262d8814882870cb427e81429e8f3be461a4f458e06186225fc4f7097d3d0e379873c9e83078c0dc42e581a60f8c1724f3f986a16b461c4f3d871e27ca79dc3e115253ce61dd83d89e6f0bf47504e319c621202408c8110c4d3cd63d383da9e670d6c33e4f31870e0b3a34dc67706ce1a6a797cc351e5b16c461d4f2b8ade15c425f4f298af6160425f4f278d4e19ea792c79b07913c8e00880c098930c9c0a04c19891a3c8c2484c15982a30641548c489e4714cc25f4f2183722b1e563873a9e3f11442ab855d030108b61168225059d3c660728f189e3b1c0c30b4c1585560acc60a4f1b9c36381437181b90792167c30b47eb8fd6186278cc2fb05393c5e17c8ee29e2b039414e4f13898e209a788c58f099a1e6471c83cb0806))))) (q (q (q (ReplayFast.packedGroup 6 0x2f240448f1719a63234097828f01da07143fe81c703c607f409e88610dea35dc25886f905e60bec194900c8df3022478b828f053621646f2838b0c2321440808373a10a218a0a6c089051e417a076c2a3035e34d40448c8d01da3c5c1b940ed991a184407580ed054606b468281af1a6a02241478d9320c23c5c0a687108c230a8c3c8808886e703ac07687110df204a424986090c22128c1b988688df3124c15186f90c12183c30884a311960dce6bb854506e60f4c34f843102f51c4624982a3109e04a4437860f0df3188c6c946b989ee14f41df4543871e0e241d183a105420b1a288c3cf0975108e0098126860b187c1654303852a29720dac00f0241054e36b87310a21047e13c85ee82270a7c182403984fe08ba017c1a3033a00bc5a784231606003c181849301b6047c08b811315e2127c5a083d107be00e44bc88ff001611fc0a98900823f00bc5a7842316060c0c24981a1033e066c578849f16820f441e983ef07e206d408f8543128611fc4a2855b04dd150e0cd8543031e0efa0dac1a1033e068c0ce893911a2150c038836f0076041c0e1894f129a254c0da8b1a860700bc5a7830316ca2bc471887050f764142330cb171fad17561608ab48607108c58182d305fa0c0c59c8b2315e2175458d8e310e0e1c346f18769138917561548d291c6116f613f81c2837f09fc14181be884700bc5a782d315e21ae438887150e0a1e8c7188493093e2d04136c92907a1019620a86f900c900be169802f1672108c13685bd16062bc41548b1b0eda071459181e30d721c543a381ce8b7b09b4211802f167202240cf81a301be003c57882a91636002c0e38049042e030455f8a4b00c509b6169802f04da2ce2211c02f16720b4c151826d95e206840cf8d2901dd041e1b5817a805f00bc1518af101ca06840cf819d05a63eac3838e7904da123483e84c1022e145408385bd1606047c49c426d95e20b4c01782a31f561c1c73c8423157e1c24377819f0336068c136851b0a2a147c5a38235009a018c03282170832107420f8b4116aa129c2ea83cf08ee0efa211c1a1033a108a2dec1a1033a0dac0bd842396b2040c581426d95e200bc1518fab0e0e39e414a81a1033a0b4c0c084c1020e2c0c5ac811f02ce033e1b58eb4805f1e2c07281a1033e068c0ce879f16d6108c067816102ba24e4471802f0015033e0d0819f0336068c0ce818120fa2ccc08b84f7119e24e41368de90ac214f406783be88472bc43c58423160606840ce82d302aa060483e84c10926041c38885298e0a38c2256c17b0a7214fc83e4461895a123a211c00f0342067c0ce80c7029a05640b08939022e0602136c1a1033e25144a48661129501660f581ad07c229c45bc85bd07b229bc3ce8deb0a52386c0dc83591d16016413684050fc509b6230826d08461ee43ac821c8b7b29c42de8b78830f0e040c3508d83de0fac0614f3186463cc2845c009000a0a840f08389006142262fd8540923b1f046f18deb098e0b7448e8a0a9fcb277c0f78e631fc9421e2998559077d42162ca845690ff005c090487390e621f4316887ea107039424884bf20f9420624884d909ae0c3283fc2f303c141f6072848e85db0ae41768f14a0f70b040e0507981ca2cd426d82fd1da641de18f8e77024941ce17480dd002e41cc77150758c6218ac31788a884e303741384ea793e63a9c3c54a23944635246a584a118f1288e83a8a2318f941d6251849f1ab141ce1759071865a0482837c0e102c641b61c882a0a0cf0d44833506b802a0782834c47b0c09419e18c8582a0cb005c17c81e0a0c7218c45180fb10f1418600382c120bf0a7455acab5053d41760038fc50919416e6ee87651bd63b7a282c5050ca54166312861f0a0a0cbc32c4f3b835a3cea824c4af0919051e1f581468aab14cc27b8555077d3f167e283d0a063013420e8414a05b106c69b4fc587a638942474e7d9cfa34ea7d6c127063e140c2b283be9edb0f845414eab9d561e0273ec4a318e939ee6bd823f1a61394e11f8d6c9c830f8c0f483b09c07013c7e2456d8d7e15b26d8c3b31b612bce57983d295fb003457e4ad5802e2b524f0c5ad13c133ce24f8ba68b7f071c2df81c2998f3e7c6454c638d2219ea549c1b11c051cae4ef872b1dd9205616d90308fa3127c63d472583622052054c0a91f2e1c942c987d08e4b06c40548c630e4a331c679849f1e0640823e8c725093e3c0c66387250152318c54987d0998f1c9424f8c6301523c0c8164c63815206c463185910b2a39046638cf3a092127c6794e4181523eea631c59118c5331e6638a9387c216c45494cf39e2239047154c6398c63db42208fd907c22a52661c6910ba52e1e0708cc28fa3036c679472581523ee2385ce7b0e960f62365cf031abd19b62ca8d8a8cd304b409245498f461e9c70886df1429126616e81b11c262b2c3f18de305191256263866c81533d440548fd0873b132409b840b081a2e1a09bc1b11be6101c74b40a99ea202a40d883e11be2394c2068c8a815306c42648fad03621324334865d0812209c70f858f0db6126424a87151c6e1e9473e84851ea63d342a4845b07c614443e8870b0e4a02a43658137073a02340c34f4185463d02336c66d09021ef43e28de30eae0a345154e41893e390282bc777067d390620684051c8119a606d866919ba) (ReplayFast.packedGroup 6 0x8442e81af007a07dc0fc83a507420dd459181ad19ee2c9c06680890102027c02b8ed513ae34dc28986071a7621a443b86870dca02fa04fc3a1019a022404f84ad109d027e044816f068e0154837409d83ee006c1d28375011203340728699013a37d406c8b310cc5027604081af013a027c050885110aa217c2a882430ec21ccc0c34699856e035c331c86508f2167442e462d8e0a3f9a300c8751122024453745dd8496050227dc71907b513e601e8089019a039414781af0302123484387f710d634fc11a866310d10d9601e8089019a039414781af0926128c7e28d308307022406680e5091a0604147829502ba060c281812486b7071413acde5038d077e42c88670c5a21aa01ec0cd007a077c1b281fd0d3209fc44b808906ca07f434c82750b2a0a0413f83a5051e13e411084fb007a180400a859301121bd41ad825f0bb91bd65e68c0510f630ea300c36503fa022434c8275050209fc1d284f909f600f42c985950c020712270c4e10de91806044835b05821d1c2ee8da3179a18046d047479d1e097a34cc36503fa070a270c6990c9a138446347119186228c31688c48deb30fc5e8884318111a666038c3d10862f3a300c64d0bc3219c426801d1119144e34c869f0a2614f483e43658bc2022478a878b051e13e41c382cf06ca07042f0808903b23c522f0c4f901120a3c15e82cf05e60d1c4f944fb81ca176c78c861b058213ec77841df819a13e404480e503be16542edc659166e140424641df83be03322a1c8cd116216642cf88c9050a223a181c64d10f9077e0d680890b2a164c6868d0903be3c5c65c84cf06061104681430381123c5416981ad0c1a19346858623092612bc7808d0083bf06b42c98d090b2a343404486f51972133c38883030022077c00a8bb113e6309c1f5844907b61e84396854306b6176c3518ea11a1d176e2c68e170bc5150e1a3808886071c44044830305e641fc1c489f2860706b438885951a1a1bd465c84cf0546164c68484f901120a3c1ad83031a16193446686a31a1e150c0ee86311d720b3a2a1c1e111320b4c2f0860c860702242ca859306b6150c0d687111a1a1bd465c84cf0546342427c828f057e0b3c31881e105a60c0c2ed86011a1e1a8c76588cd102e167c4de4601835a34244f586810a321a442728d071a0616042f984410c02113c45a45db811203940d6848d118a230c44a9049092617842cf8a6f1a010d6e35a835b0abe06022a1c1ad0e22165468686f51972133c151859309f20224072828f111a22243268d0b057e150c167863103c2220418185db13de223a2edc1ad1a12343435185db0bc2343c445888513d61a4442445438a8641fa388c1ad0dea32e42c98d090b2a343427c803d0112039414781e303b227cc1b187111762080c1678e75071a0e2c68788730d4621ac07d88a88e23133c1f583db0f3a1bb47268fce8deb0a8c0d685931a12165468684f9007a0224072828f05f2005c164887f024e27cc2b09029098213541b182cf0c6241942c58285114a17742f98d070ba228e423483be8c6306b42c98d090b2a343411b827504f6092437a8449184d13e604483a307660ba478a832b09f241cc83285930316096a27cc089057206b415d8d0b065e0ecc27c8595028606b42ca859309ca343468485730aba157c3268605116e23342ec88c689f306b404482b90576342c195832f05d20ecc1d185810ae216542c981431a1a1ad430284f90c9a1384452403d811200f417480ed865a3c5201ec08901ca092c0a2808901ca092c0a082f913e618c426d871120fa226c78b836301da0a3c0d68201040600f468682cf1cea343c2c98fc51a12340435188b88e230224072824b02823c5c17c89f306c60a8c076812d035a124c73b820105a23f3c25780f51a021bfc1f0874c8c630224072824b02823c5c17c89f306c603b4147848d04e239dc1c58203059d092e27e85030919050e0d68d0d1972342c26781178c9a230a076c08901da0be450f81171de103b604480e5051e06b478a89f305460d8c07682cf028608dc018824b04f609242ca86311562309c6848d0d08921bd426084cf030232e40ae831e8deb06b42c6875107ba17cc3ce87a11a0e1b8c39685cf07ee1a0c6878a290d22342a318c0891cee296c7784143a0ca0784008813c81db27cc78a80e5071241fc8328011028639dc24640cd81120a3c0d681af1a6a341407682b905820af46c986f5002208042ca86551b2a19343888747156207840188389072e0a8406686308e8f022414782f305f20b3c2de8f4a8e2308040088089057a0ae4147803f0e220bcc2de82ce8e23022416080110b2a0ae432a8201051e2ac40f08031072e0b2484286308deb2f2404481ad1a0a03b464686f519a604bc15c813d058206bc69a85950eb11bd604481ad1a0a03b415c81af1a6a0a3c17c80dd0dea419415083890ac51bd604480dd035e34d400b82f9035a341407682bd05720a3c0fe82cf05920a840a2838b09fa04aa076c1ad1a0a06bc69a80890dea07fc1008f1719a632340768bc9027a04bc42b46f981f621ca076c0ed054606b468281af1a6a0224646871103fe08045e4874719a604f409781c70eb20bec37c47599b26365432a864d10cd1d1e0d78d3505461cc678b80888e230a8c37ac1ad038a3412076c1ad1a0a06bc69a82a30eda)) (q (ReplayFast.packedGroup 6 0xba4169814d007a11f409e846306062f3a231c14d007a128424087bd1cf20424097837117a10fb622b83cd825e218a1b2c089035a0b4c17d8d0d007a0be465c84cb06e20d946854371829a00f4250878e86cb02240d6803d05f232e41b2849306e20dce1ef8e5086e306b40a6808905f232e417d8d0d007a132c169849309021ef473c8109025e2ec4008812d05e60ba4147804504060b3c15f8e7e86cb02240d6803d05f232e40a683651ea234021b2c28f01120bcc17481890c460afc16782fb035a343401e82f91972132c0a6847d07a206fc5d8813d060704bc1b941bf8312022417d82f905d200f423e801104060fc422b81411186222401f859b050e23020c4c08905f60be417482d3029a00f40d6864b0312343465c84cb0c6e205c3e184810926127c68086c507a1062604482fb05e60ba41478189058206fc0fe8659059e14043128371038d06fe04489d70313022417d82e90ca905360d78c750b2a06240448fcf029a0b0415c8654831302240df8347011205347e782c1192606bc63a8595192a19340d78c75011205340df82950b2a3f3c14782bd05720b3c0fe81890487158c0f041bf8112090c15080dd1f9e05341608c93035e31d401e847d0b2a06fa08bc4c7022d090e0448fcf029a0b0464981af18ea00f423e82f905f606fe62f8c950996193484288c2831332540d78c75007a11f400b8c5f08ae132c461414d829a038404441839d8a19620a6c14d1f9d033683a8710818b06b42ca864d1a19027e0d681af19ee0224318906503c6080c5d8809d87d6169c5ba83da807b022406681af035a00f467b809d057209cc78a409d835e00f40d68cf701120334072809d1a760b040a6409d818a124c04f809d035e00f40d68cf7019a0224147860906060a8c15e861b1cde31d40c18d3d0c9a20ac404880d0dd61c3407a81891a6212ac0df88af0b4e16841e681e31166070c11387d51a6e16e446541bf825a06bc0d68cf707be091c5da801f00462134141888c83130c0c15181af007a02240d68cf718ea0314249809f030634f4415880d0e1a03d40968799013a0af473783c91dda0f7c5da800f040e01120c1c0cd01120bf426d818313e50406313881707c226f2062c09f035e00f40d68cf701120334072828f20fa3bc459a8af30982176c69883e107b61e7470283c906ea39f204fc09d035e06b401e8cf701120334072809f1e2a0b0415e8d3b1cde31d42ee81011a62128c06281891de1031601e81af1a7631d469884a3011203340728f2b018a13fc0c48c18818b00f481d81af035a33dc1218bb5040e03140238c29033209e41f08600820306bc01e8089035a33dc0668f1518ea0a8c4f9903b01ca00042c681bf03021234286815d1d02124c253836502020f3c1238419176a34cc7f384151c961c22080c1af07de2ed41f6812f10b204044284365851e118a0dfc1af035a00f467b808918ea0b0469d82a3019a039414784c106ca3f1425584a7037e0f7c2378bb507de0efc1ed84d70f3a3fd469e446f89823f9c3c28706837f06bc01e81ad08de33da04fc03d207602740d781ad19ee022406680e5051e0c3404f8c75037e060483e90810982134c24981891a6212ac18183bf05460af473783ed08df091c4228bb487db06bc1ef83ef07b62ed4316879c837f06bc01e809d061a31d40d68cf7019a022414781bf0c7e121c5798d310312128c69d83758582188a0dfc1af007a027404f8c75207606b467b8089019a0394147848d0a6606fc82484a70cb60c0c15e82951cde0dd41f68bb507de118e28d83be87db0f7c1518089019a03942468493025e3f9c433885b0e0e13e437384771c9a166c4324375819a0224072848d094e06bc01e81ad19ee0f3c1238bb5025e219c42e885b0b3213e42398864860706bc0d6803d19ee02740668089051e0d6c3c54247840e16f402341bf81120334072848d0a6606bc01e809d013e31d481d81ad19ee0a3c69885d518323cac27f81bf057a0a547378243176a081c0628047008a06640688005020e058a121c12f07da21720dfc089019a1e2c0d7803d1a62039424684930a1a02740d68cf70002163473f815502c239bc69981bf0f2a106420e807917e9062626080d987c23aea04fc089019a03942ee409d81120334072809d013e0bd42ee409f819a0224072809d049607dc1ba81af007a06b467b8f1513e60b047a48349071a0e2469d85dd028a34fc07c9079063e34f406c84d90c9a226446685530d46027c040818908c6091a04fc1af18520214048884d116e11bc228409d811203340fb83a5035e00f40d68cf701ca0a3c04e903b05ea0b2483c81b520c2004c69e85db176a084c69d864d0bc20fac06b8479115d02760d7803d019a31d404e809f03f32b0c5da41f781ca0e2c836409f874a06bc01e81ad19ee022406680e51852027c1a3829f05420b041c782f7072234ec69e85db01b2193444c80850122213406a88b6813f0334060803d035e30a4002809e81b306bc01e8089019a039469e85db0605027e01e8089019a03940d7858d068e0a8417b83911a7a05b4267850d1c0634ca04ec3a5074206bc01e81ad19ee022406680e5003604bc1098853013a20fc010885d013e30a405c8bf51daa275c69b85130c0e34ec43488770d0a17cc69f8d3906921abc050c9e9053d027e429809d107e) (ReplayFast.packedGroup 6 0x71c34185cb042e171469b41178226027c0d780c51a7a0f441ef800105a606bc0d6809f19ee053401e8089098e0f6c3d18e370c163a5431b8d3b0c960dd2089c03d035e027c69880a9018a00040d68cf701120a3c2ea81af013e34f432a8116818b031404f808900020bf417b81af035a33dc147835b01c2044a062c09f0112000417e82f7035e06b467b82bd1cde031401e814d013e06bc04481ad19ee0b0469d84a1054640ec7c88e510f760f7c38283d11fce287c1238bb4818b027c0d78001011206b467b803d029a0b0469d84a105fa40ec7a78d30800306bc04f814d007a0224000864b028634ec250815905460314406870d0f321f0c07a84811f2204b4260903b01ba049c0078bb51ec234c40c1cec51e91056609480888287027c0d781ad19ee0224160812981c20a72066c27d042503160d781ad013e33dc04482a30582185c69d4001813e06bc01e814d025234ec25080c50b2234e4699809f007a022400081af0b1a11044e180cc8253022406281af035a027c67b803d05820dd476984932076164469c8a61088234ca08bc14d007a06bc04f8d31093e11f469d84bb0c9a22fa062c09f035e06b467b80c501120ae47568bb5038a0cc469e814d007a11f42638ee307da40ea066cea11a7d031604f81af1a7a053401e80c51a76128432688bf019a0a8c075c82b101a1f0c74a40cd914e06bc0d6809f19ee02241478ee305360d6c81d8a1f07160e3437c8866818b06bc0d6809f19ee34f401e847d01120a3c1608b4d06ea3b8c1ad8a1f20760e2c22b8462813f00f423e8089051e0624062809f06060b043b68b4d038a3c5c0e38de5071a165484280eb030603341ba849306e503ae01e847d0112031404f82c11e2e06241478b4d0606071414e81c71bca42142ca838b01521db409e8ccf08c635fa04fc03d08fa03ac04f80f92109027e0758089018a06b465c8f170576165459b81ad0112031465c8f1705760afc0c481b11ed20a84147809f068e0b3a04fc1ad0b2602240628cb91e2e0aec2ca8d0d0546005c0d88f6901d613040c4803d08fa027c318906504062ec423b83eb0ac213748148b2b1cc2150a075c089018a062401e828f035a06c40758cb91ed23c5c13882a105460afc15d838b0b2a0b3c6868593098e027c32580cd0ace1ad2075c0f9011203140c4814d007a06b4264814305760a740548d0101d62ec40978863025204fc258862281d702240628143057600f4264889d0766045c0a682051112164c12088c10b3616744618e51066603ac4314143807a132407c80c5029a06b47a88d010286218c0a0850709620f420a1c1430312228c04480fb10f2038404481890d6e0564150414381f205340d68bb1027a0f3208bc089018a06240a6803d035a001c0088017053a2ec465c82bb025e132409e8862818b06fc0d68117018a32e401e814d1a1612842ca84c902863c2445d41bf818a00f423e9084823714ec25c40c5807a05340d681171a1612840c4808901ba005c08d8127098212043dd86e30e620a8c06286168237022408d832d1e2d046e044811703123c5c04480dd05a20d8c15041178312053401e8089051e06fc1818365022e046c24f84a11afa0f440ef801701ba2cac0058243028a29ac8458ab08487165404480dd002e062401e847d10fe049c2b084dc83bf06fc0a6803d01120c0c1b281170236127c2508d7d07a20f4c20c83df0b1a077c00a8c3d0ece36220efc14d007a06fc044818906060d9408b811b0942336413a8bcf025e04f415e828f03be09ec16781fd048509ee0c48859007a11f41cc861083bf02240c48303029a09d409e803d037e0d9408b811b094216540ef4275837e053401e808903120c0c1b281170236128423e828f00220804558859503c2115c6d38031072e033208dc08903120c0c147827500220804558908b023509d645f8089057a0624181828f04ea005c16482cf03fa221c0f0827b0b3622f223bc08901ba0624138846f94b621fa164c08901ba005c0c482a105920e2c0a284fd04e109d60448189060604f443088bf114200f423e859504ea18bc22b88ba84eb053466d812f17a1077e0a68da719b22f3c09781de822f02240c481c504020c0c1b2814d007a11f478b829b027a09d41c6859508ae045c06684a11b4d09d6147827486cb165432a41bf81120c0c0df85010b2a195a181c1ff057207120dfc493031202240df836509fe13dc281859515720c0c08bc03d06e603341cc8463022e3362231c03d0996418a1b9c03d19b62f441f58e5086cb06fc01e847d0926062404484b90ade15ec29d851107be0fe400882010b2a078426e8397072a09c40668e5119b50c0e00b80dd024d06fe0c48089051e06fc1ad829a837f00f423e818901120a3c15e82cf03fa070c018822104fe0a042ca906503c241ac50f801109c205a427f857b07f1062601e808905a60be417d81bf19b6062466c84c706e10626044836503120bcc174828f060506fe1b2818901120bcc174828f037e0c0e1608621038a071c0fe8e2c837f00f4264836501120bcc17482d3029a00f41478303002208040df84a109021ef473c8109025a00fc7488e3d156106fe181836505a600f40df84810f7a39e4084812d06e62ae20dfc36501120bcc174814d007a0a3c249849f1afa0f4474881bf059d0c0e04482fb05f2))) (q (q (ReplayFast.packedGroup 6 0x3e41848b3b00da007c606884101f216142bb81ab034a162422884e5013e03fc2218b8305be133c1db40ff8b0a03e42bb84e5035606a431185bb156e014c56880b911ba03ec48d409f953a2bac16f84cf06ca2b4a00fc01f013e2c9200fc0ff003e002400283b5034a0e9c0d481210246191c183409f960a027c2c8806d003e03fc3088005076a06ac1dc81a90c7e07140f1821300820f7c02a865b05b60b8c5bb465b839e1d243d280c307b2110c575463f800a06ac0d482a3037a00fc31f80490e4918fe2c2858907f206a45538af907d607bc3744611803e01b402480ff16e6117622e82a30e49117668981c481ff007c002800901fe01b40d481ab08ba00fc0de861100820f7c0f1809f0c7e2c3459780c30b222e2231fc45d00da007c0d48005035600fc07f8009037a184402083df0092150c58246118b0a15dc0d281a902463b4c26e445d964a007c07f8009000a16142bb81a50352027c2c884dd024611722e4c64d155103fe308863f013e164400f8009000a15dc0d283af0b120ee41d381a90d623a3c0608ed908a203fc5758f47046617bc09081230b920b4c260851115c60f4c2578ae90caf189c327c60b04e918fe04f8591003e002400281a5035203fc090812305a613043088b6d16922d9c2d98e0308861444286860d1686123c32684af16c118461a6851f1d8d095e1f08b4281ff15dc1d3809f0b22007c004858509ca3a9c0b08490813f007c002809f0012095c07f8b2484af012412b809e8bdb110c2248b7e84af0ee41d382570aee162422781a503522d245ae8b05088618444af89a3035f03f40ef40ff834a06a4090812305a613047728b5c813f06ac0d285770b12113c1dc83a704ae227a00fc1ab034a027c00f80ff029e17b40d740ff81fe2c92319c631069d03fe07f801f001a027c2c8845d960a2a948468b6681ff007c04f81ab034a02ac2f680ac810b06940d3898b010a25f203cc3d900061e9a00fc5770b1211441d38ed91082027c03683b5035606940d383af077206a45a48e6f15ba110c31f801f11fa237407f822b00f22d5c20c85ad0ece209474e83df098203f43d58b051bc6049416981cf03c6008c0238aa481ff110c0d581a5047208f41d783b904662b0407f845d083a2d0c1cdc3cf07be3a2a07fc5b5034e06ac4758a970b0a15dc1da81a503360e9c2e585c9125e17bc1b085310b221ac432c8b670cba0e6c346864f14b1007e31f84430bae15dc0d281a7075e0ee41d381a90ed602144be801f04662b042da805d135a172c2e489b70bde18cc4d9401f888606ac0d381a9045601e45ab84190b5a1d9c4128e9d07be007c3d58aa51bc60104023800f03c62c1407f81ce8c7f110c0d581a5034e06a44af8917134618fc115807916ae10642d68767104a0f7c00f80fd154a2c14325c00f008118fe0d58917034e262c2eb8577075e0ee41d38233158216d402e8a110b96172450e85ef143218ce1b085310b22084435888010cba1d3a04fc06d0aee0ed40d581a7075e16241dc83a70352113c12b89550c6608ac5a48b5d1cde2b7456085b1088208fc4c5891701720174552809f10961d9a319c5770b12113c4aa83b90356069c1d7823300f21064319800b013f0ee41d382570aee162422783b503560ebc0d48b4916ba39bc56e85b10882027c11f8767001e257c48b801f154918ce1d783b9046606ac0d38079083215dc2c4844f12aa0e9c12b8b4901b6027a1a7c577075e15fc1d3834f0a423b1a318c1a5034e0ebc1d380e315fe2df2308c3b5075e0ee41d3863080db0ebc1dc822f00da1842318c23f1cdd188e0d288ab134d18460d581a700a601e2118c44307b101b603683af077208c43f2822e8c0f053439e400180021982300c001162d051e00081468bc3000475545db80023c4a0a4c001029116f60008f108b73000480a459b800237f22ccc0011ded163e0008fcc8b1b00047f4457b80023f62204c0010811158e0008a6c8aa300046fd4543800237c2288c00112c913fe0008ee089f300043db44e180021b52269c0010db5133600087e88973000458744ad800238e223bc0010ef9118e0008e0a8877000455e443580022c021fac001104d0fb60008632879b00043694373800226c21b8c00114a50d96000881a86b7000436642c980021b22147c0010da109f60008e5a84f7000426642758002387a128c00114a9090e0008de6848300042c7421580021f8a001c0010005077e0008df2837f000421d41b188920f720d7c1ab034a220a0d6c3e30311019e0008066818b06ac0d280c4831300044e541598b0a16241f941138002044a0a6c0010db1045e0008e48818b26840628913012223e2062c1ab034a0fd2036c3c1083216242bf843700da045c06241438aee06ac0d28589002a02ac0568251089d045e00085770b12164c22789551082044e1f089ca818b15fc2c483c1086e10d4115821708320f042c2858907e60854393409f876a06941d783b9074e06a45ae8e6f15ba2c142d88447047e20944af80fd134502262c28577034a069c0d4801702be2bfc4368a26807b20cc000c1af035a022404f8cf7000200f415c8325038900f600082d3035e027c01e80c51a7a044c08b8493098e12043de87bf1bd61f0437b83db0c6e0f7c32583cf02860dc469d4143883206bc0d6809f19ee02242c682c10c42) (ReplayFast.packedGroup 6 0x3a220d4c01f0b15069e00f83be834b007c1674163809e000a0a1c2811d4503f6750834d05a626ec34040fb85fa0a8204bc0731cb9021e111807f850a070a036c3cb00c33814128405f831612d4091805d864e051202dc5b108c5007e0d381ab047a2d2400f805b00aa106434c820d029a1da456e805d0b6216cc5ae8b6d0b222d9c02f8ec70a1a147c04b863280bf083419a834d14762cea02ec05b00aa2b7434c80030f66007c20c84430825016e34c814d0ed206940d3805d066a016c4ee8699041a2cec51d875d16ce1654592405d841a01742648699034a069c76381630a1a0384036405d834a069c02d8aff16a1016e00f869900061ecc20c83a70a1a19845a4402188863a7200fc05f15ba2b0402f80210b0a15dc2c4801f08a2149c02e85ed010e016c2c884e480b70834293805b01fa06ac0d3807e80b706ac0d4805b00c216ea036ce971675017e0d581a500be10f405882371582007c0d581a90a4e18441068699029a1d2402a814301f6377c592405f803e06ac0d48ac10a4e18441068699035d01760d3852100da017c02e8988874f06940d383af074e196c0b346998356069c11e87868d0f16b426946799f5e3f7233bc2571ea5198e2678f068cc310542d98b6c8cb729dc0b2464b8b520902323c4c103bd18c62d582408c23016c2dd805d00c3018446a45bb8356069c0d4805b1276017c467457f8992077a293c57f0a4d016e0d381a9127e06ac0d4895b00b6236a2bfc1ab034a069c2bf897b00b623ea2bfc1ab034a069c030805f11c5152e28783cc82b3132c0ac4527835606940d3899f12ee017447b45218356069c49289f900b6264a1f9c3e31d150ee62d98e1c80c71bbc03143b79232282a1dac49315350e7e39f827a86bb000c3cd423d803e38ba106c0211609082e0708e8c836b16a4385419b809a05320c2c04d0b5a1e0a0b8ce1b155904c637682c881cf07a474981ce813f07a40dc408981ce0732010cb490042022402881a501b606a400281230982133456e402180422b02044c021003e211c560402181b6008404f81a5034e022204fcadd041a06d400f802101f20ed40d581a50336069c1d783b9074e06a404f825504162a5c7378aa5163a07a405c890911ca234c47a89051206149c1ae854b04c608f40b8818502620e7a04fc09f076d08360da809f076a06ac1dc81a9001e00fc10683b795aa2cea0dac01f036a06940d480db038e008476382950242004c56e801f034a06a40e380211d8e06d414a8125098213345a4434f9cca073a073c14d0e9101fe477891100c2249a010c1b501ba15dc0d281a70afe06a4010852113ba001409184c100fd021671b827480ff039c286815916a100865a4801f036a037456a80e70a1a0ed40d581a5075e16241dc83a7035239bc1a78f1f04aa2b74221807f082218cc3d584c11bd6378c092812307b20b4c00781cf154a008401188dc80ff06ac0d38419010a01fc560434f874e0ed41d781b515aa0ee473780dd01ce06940d4801302460484260848705a616ec552836507be0f8c1e88b4284bb05347c342579bd608520dac09f167505663118484813f0ed42c48585036a09741f9834f02b2005c12b809f01ce0a2c0d283a703520edc260812505a60c1c59a8493029a000c3a4879b07922cb44ef8aaa876f06d412b809f01ce0d920acc1b504ba095c04f80e701be06940d483b7024503160a68812813f06d412e80df051615dc1da81ab034a069c2c483a70352059402a800508a2048c09084c109b60c1c0ac80411d9a164c12b809f018a3cba149c7850ec906d612e80df0526003c0d481a5036a0b4c0d5803f03c6048c14583b5074e136c1838c0d075e0ee458e8af705522b1a1dbc4c106c90a4e2c2858907f2097406f81ab034a06a431880050092048c02084c10526015400187a7076d0a4e12e80df0c6206a40d2800502460484169861108860f442438ec7066a130414986cf0ec9184602483d1095e2bec5c086110ff118fe26084cc8c67110c3bc8e09082118c612e828b0c6113760f48f0e869f06ac0d4864a84bb0a2c2c28577034a06a406d84dd01b616142bb81a5034e16241dc886d0c660014009800f02c605941a786790cee007c22883f9108e164412e8b7104ae2e141e7434f85160d3a319c1a50352036c3194425950a0d6a12ec589077218141da8213074e09740628ad715ca2a7421281ef13b217644ed44dd89ba22b2319c1210c8e048a26ec5850aee0ed40d283a70352137418380170245188e00187c48c2305343b445bb835606a401f804103c60f7c1d8436580063cd2042c1ab034a02141b285bb00c223dc048890c8b7706ac0d281a711ce02444714365834a069c02f808700ba25da042c06d00ba0212036c1ab034e243c03088ea803f007c2ca801f00da01540a1408980aa0592036c01f01122b5403640978992133c5c44089812e01b400f8633034a069c06d816301120592036c06d160903fe26781de80db2104036801f16ce133c1b2835a812f025c00f806d181a2b7407f8aa4813f16142c483f904ae03142888ae2812f027c5828009000a06940d48123098208dc420806d003e303456e8b4908861de43d086fd012e2a9405c805315810d966068deb06ca0ede41b8a9c86cb30343bc83db07d62aba07fc5850aee16241f5845107f2031204fc3b5074e)) (q (ReplayFast.packedGroup 6 0x2d1c20e85b300c9025e24980a515e101ce0988026806f00dc578849300e6025c0068adb00e2029204bcaf10926025c052c5290591025e0168b4f00920462039caa30342067c0d1803709262bc407887070dfe1c34373827d004e0f7c0398abf009a2d1a039cb2916aa2d1c2d68240806f00b45a780371606037c2bb4037834206741e883df006e13ec0824037805a2d3c260802f81c61232016c1a1005e2c0c016819d020a1c543d18f4d07be39e43de840116822484069402f81b601cc005800f00262a8c56d802f092601c401b407380922bc4016840116820d9413e83df0dfe2122017cadb00e200bc591802d1c562e2a038c04f168d01a62d985ba805f00bc578403788022d040d081a306b61b9c4fa8026805f00b401787050f76201c01787071bd610045a0802d0fcd00be01b8b1b1c62124c2008b41005a0f4442b8fab15460a8c584802e806f164c5ad80371f560a8c1548f17167100de386857b168d00be0d081a3106e29e4012402d898e2d942ca8af103422c8c0178aa3005a2c6c0f481a3004a1bc437f84c716ca132458188531f5500be0168b1b098e2d942648b030342067c0078af110a62144077402d805a132458184c108022d040d0819f03460f441e7849300e2003c578809706de01a40e2802f07aa23a401b893c805f00bc1b7800f0a7606840cf81a3033a01cc46788e311d60434234841280e700bc1b781a1033e00dc0398475024a2504052835e80d3085c20c81a1033e068c15181bd01e6010c38480730dde01a455f409789922c0c57884930342067c0e382a310aa03ca038c02d08022d041e883cf0a76106459184c9160613040d081a31546039c04b81c3038e0a8c73b812501ae2bc4083884d085201c40c783d5096a114446e40d78342067c0d188cf127a11d414183d501ae02944a04097954610045a083cf09922c0c260819f0346025c17883eb11d10bc610b841900ea12d455f806715b5039e2638b6509922c0c16982fd06020bc459c85bf042e088455f80670f1a2b6a016cb2307be00b4169802f01ce2a8a016c3df164600b43e988470e0e37ac42547d388022d0457884c716ca132458187d31636215442bc1a1033e068c7d580f10546124c0e281c707a629ac01d836f119d215600788518dfe214413e47d38342067c42981b90fa603ba429c2a305523b4c59c48518092247a423caf10342067c0f181eb1636071415180ee81cf068c0738b1b108e078c42848478342068c42381ce805b0f7c59188530059212e1ec884b168d214e55181e303d22c6c428c1c505462134578484f802637d2426c1a103463eac01386e70e0d212e2648b030982110c25a8ada805b0f7c0d08aa3034600b4376879d07b2131c5b2859116b611045a34849924238c2423ce630059183e2d984430b7518360d081a307c63c14013440195e2127c30686ff0f2e0f2c30687050f761c3c24f827b090610045a3460d893e38c20edc4c70c1a0f7454d860f03b521165e388438b5a2f2a420c3e10d8920fe16f905a8877106c21d41b5889206d241ec3e114150ade15b80d7106711d42e8482780a2273a412c2ed0441206e072801e9027114c4fb84b490130c340fe81a490030e94179821286130c241d082ca8e971d2c1ee47fb88863c023fbc2b900610dc6221804f06e20f4a3f4c04f02991f9602785b11c45025602580b9012a0d6a0a7c0510316036c0a781a50436271a0a7c051049a032c0a745078a0e140c2c0857907a210da3f1c1a5044e3a640e3443386c610ca2abc55708d2069a3eac387038e071419282ce8f7f0f846f047b99dda2f2a311c62309011d8e156876314551ede6ee8f951fcd1e8612481e081db17742818c4901d91e460e381c30546078c7f3892d1c991e3e2108e668f0f09dc12a83a304251e163268a8104291e0e22385b1083a3a7214ac29513d51df61f58f390fb51d8609680268ebf29e401547598fbe3adc733419982ca06640b5474f85ba17223a6c4c10e8f290c1e447338b6636a2398c5ad0836158a393c4411eb91c662208a950af510ee221843a8c2f185c388c6e304a11c2e20f84f88df30a1419281a48a630d243408393054105ce298836102e501f6002807c8deb12ac1e946e983d21b6e16e8a88803f007c50246d9809a045a347c3610d1d1b560cf8531152205fa1c5c2851d45047e143811e83330e2c0cc415f82be29ca04bc475012d1b4e11f8c408da3129c0d346cf84ae282a366c2e3099e0422293c4af0a4d0e1641e873307091b260f58ba48d8b095c1ec46b9842a37ac2cd83ff07b10dc620c83708d3310c41e946979f4635dc330c4a11911196e5048d7c8c67329c1548db282470cb409e405d824604ac281805c80bf004c02f455b8ab615840c046119bbe39a408545ed8eca1ef43fd43b7898e1d943b48deb0f860eda102c203040a06922eac4af0aed16ee287846288b311647fc8f7c8b170f841e243b9809e110c1dc45778aee1232057c009000e02ba2c4ce65039916160f78696803f007c2ea4577803e3f122aac01f0d71149e00f905c8a43007c2aa4433803e3cc2209c01f1f590efe00f9052875f007c219422d803e08b21d3c01f1c7d088600f8220844f007c1134327803e3892167c01f1bc909be00f8ec28063007c018423d803e1fda10dc01f0ebd083600f826e835f007c10d41ab803e) (q (ReplayFast.packedGroup 6 0x193432786348d4b1a542e7469b889200d2347c805053a0ba40d2468d888200d2344c2a10cfe0a7c1b68323034919be175829c8ccf04b457e46599f92205c3e087170c7717b40844131826200aa2c6caad0fae26a20b1c1630b19162e16e858a8bef07ac2fb8f848c4b1d946ee4621873e3e1230fcf6316c5179627785e48bf312841fa45f79db61cf22f5c14d0af5167616e81eb0b173b3c49b457185ba3e022b6c5ad04f5157e13e86ff1fcd021628780848aaf39ec619454d89260074294450185561422194c6210c4a1404194454b87d607bc3758b528a6b199c3ad868c8a5b069c25b84270bf21732295c29f0faa0a72290c3e10b1629141ed450983ea06e227ac5b10e8910ee027843a89d30c94404430986460c2202fc0db00bd12962d989c288f72c640e344798b5e19ba23ac3a31001119e2d68f0c88cb0d1c83740a5801e029222dc0150f4110de29b869a81f7037407d43978ace40a21c5cb29086208ac76a838b0ba100ee23c803b20810e1e1f581ef0ebe20da1c2c0dd002e0be4093436f88ea14821b0c0a91a610d5610c8998867b01342a54085810a1212197c21918710c861c286a4863b11ec419413389ea0c840998382850f0a1c8344307877606da163d0570b0509860278d66844b0534547401d8a6a007481383690d22187c19787c884230e5c1c4867c8357157c80241a998c6157c80341a38cfe156433e41a188d2155c0d58c6281d30a544f58387060d02f61c48030803b1a442e690270c3e0cbc31d865920b20b1c1a686910b9a14d481387f50c3e18ec7fe8571065e089432c84e90b0215e482c83330c120dbc14587d306d216d432e8ea107260a540d4822d034a175c2c984370072098418683c1008e03e400e81a1034602f44c0897f130626143b58986817b0c7405e83610d1e20b441a877710060cf410880e912b10cf64e989c106f20cf218ec9e713da27944f8852d0a55068647288d3120e242c07484a4803b142423281a1003a0c7435f835511d623a447988ed11de153422d435581d224c449589351246153436a431d91e203a4499401d863a007409a871b0e3a1c843bb8eb3100608441aa8467132e0f544cd446782fe03a4543435594ae28341aa899088cb1194233452b8a9a15b2233c8df119e237446c87db11c11196233897112e6251c4b7896d12d21aec295817f0a9a3acc232446788ce17dc3ff87770b3a259c4ae893d06ab0de41aa833c8ae30894348863b20b2409c30f832f0cb217342b882c70bd627ac75042c7a04e14d41b486910c3e0cbc1e886d704560b1a2b8c2250d22187c813832f0c7619642b8838d0bd61ad2112c6910c3e409c197863b0cb2416411285cc88b7116c34442258d2219f481385350c3e0cbc10d83d1044a1b5a31dc691204e14d41b4861f065e18ec0d286ab069619f2354c6a90fcf1474631463b8d22187c3f3863b0cf91a2627586888fcf14d411186910c3e409c1b4832f069a0b1a344c6bb0a561a2236bc5790b0210da344c6d71d661a22232c1a309da11923e9c39700611f2634882810436069433e86af0d5618142c086588ed71aec29586890a9a116c548474b8ed62374468809111ad129629584a50f921a22284c50903ea31b2391d03d0c0914d6348861f0a6a19fc33e863b0e4514d61a68cc3204e1a4430f85cf0e960d8c19782c70fa63b1429a85fb04351b5622d86d48fb7153422d86bb0da914d629a84730c0a0a1476a84368fa7330c29a86910b9e11cc28e81a68e9b17a433e474b865e318c623838d06c606942fd863b0cb215c480347238d22173c44d85e9207d04ce39181328b8711242d7825707b916a64de82408a0716a42e1404187e20f4428180408e8f0bf426d819e8e8b11044b5898e833f3c540c08ef10c36067a394c2bb057e0692388c51f14ce1e7c1a68a328e130aac3f586c08e0f0cb450f46f187c6110403c46c587d61b12377c79b0e7e1e4c6f186e5839e1b2655081b88d2f0b6c7f241d384ee0e3c0e943f7866204f21acc4cf025e0fac7138ede85c31d2c1fb42d78892044411f87450e5a1792135c1ef07d613247a683b10f3a0b8416b86ed1c361b8401487db0372169413580bf06b21b920a1c691079e330c0a185cc8ceb1a442e7465b80121752232c4650dad194e1a2867c8c7b18f433a82a08c1b095c76f45098d922e8a199c509066619622ddca3d0381111e2d8844708c514a634b865b1b2514166388cad05563262106c1750419137e070801e88eb15cc2c084de882701341e64401856620ac0f58f5f101d0dd65c68301809a134a178c50514d2194a0dec1eb1efd067e4f986490b2239aa0cec23f08ed063e2248a60827712bc2474119940a0ca41ba4107a0362f32079c5a9149d03c61518f1481df1c4441540e7845610ac66140d785f63a8204bc419198501ce32584490e5101c61f080658e9a20ea01bc073005a2d3c0328aa3012e06840d1803716820f8c01386e70f261d1a032c06501ae2b6a032c07100c9035e0398065009237da039c02d01c62d3a032c03716820f841ad8deb07b201cc5518b4700ca2afc0168b4f087a110c2208adb16b6164c7078b23046e37e406f80e516062a4c59c4073806e2d040d081a307c601ca052c0df09aa04ec0934097898200dc3068b4080cb025c0168b4f01c600dc5a08a6716d6123c0cf81a30a1a) (ReplayFast.packedGroup 6 0xc8c16886950a25016e220805a92a736442c88d94929f3ecc2c1494d933a291a4a5c4cf1e15200637a842d0aee129c40049499862304c41a8c3e928f1e9441b49459ae2291c66649438bee3252183c2a9018901660f5844307c201641838230869f3cbc1a787438b2230fa34fc743148d14de3538f990cfa14dc34f48f191e20902372c1eb0e7a1d2437248a58b5a22924a0c2f503490c7e260817d063d24fe6c186871b1d24f60f58a0e918316c4460493b803a363a49cc5b11fb524be1f5892e926b02e41f581ef03ab07541644933899224c616d808c925f07bc21a41db85ba076a495c1d50f3924a606d8e3a924f1ca42fd8674924b3e1464646cd8e2e1b32491c5f7191924863cd8e32923705f4092491985ba031248bc5f7191118be3d287c30c5d244e2fb8c90833b11240ce49118f8a1e9c317c62f20a1243e2c88d7e89bb124c24e801d1879115615584dc808f115402348b1829a3c3c3a482a3039e0b4c14e43b183d60fac2848aa1076114062d88808869f131c48e82dd11620d3a05fc2511c3607ac1f58501017d24361ef8b20876b131c1da801c921710c40a149098b6222f2483c7a3120b38dc4ba49039e2e3d04832439f873e2ab2480c3eb0e3123fe1a982c691fb237c205840514e123662d888d890c304b443048fb902229143b148f981be213a400c0df100123de55d801c89eb412427a813a91a7131c46948f584ae3d5246cc44111b1195e267865691e7110c0a348f18f4a1ec424548ef85be2b2a476c4c7099923ae218856a810b132404244f58982143427a48e9802a37d2473c9c9048123962658a8c91c707d455648e185562b2a46fc0030f4e0b2470283e11506134a46ec04f0886118a46dc4c70291201e151880691b3077c46bceaf08c523561f08fdb00f20ff40c448d384ae263a468c5ad1199233e0278fda919b1fa412048cb85a616e2464c2df0189231e2208840918b110403448c385661542380c04909a50e0e1e884b11dd102fe10a824109a61b9c37587e9009a00ac01485a50b4e0e0c38080be918308fc1fd48bf87d61104741442988520f3a45ec4410ced183e027860e917738ac7d346118006184245cc1eb07c211041ec8059060d22de03087ac89e30b7427848b5898e24743de8a8c916707bc2b448b18f7a3ec2457c5b3115122b671b84c7151922ae24f84e0862b07ac18a48a9898e0212453c3e10d731ae42b148a5883600822f0c3e30bc10c2e07280df0615104e20e8413149a2bba2dec41d009a044a270c5bd09c2045c2068e4291470b8c2b448a183d615a244fc41d022d22760f485689133089c2a081c6912f0fac36748959c6e4142448c303044e41ea316c62d0f7520262638808911f404c3d1488d9f4a192a445c27b04a22a7c39f86e1092633d40dc4671853e0a7419483350d0619c2444c4930bb513e627c8685083220c430c488789921f52441ce47141515262a48882910b131c1f58e47106d220e24a862f925a282a2c6c4a105662ab42c68f7f0e7618bc78e43158ad209ec169873f062a0a72440c449047e162243ec2dd018a053415187491ee607120fdca8b03f628d243dc42100d921e61f18eee90ef07a410a82511bc6386c0e78aa1013d21d60308f6090e707a431047e185560b7c26789a5107e3c843b2802315cd099e13386b6813b02743f0850890cb28d45bd81b8817b08040088ab1017a078232dc2d107460ecc72c886504b5043e293865b021d1f56097838687771f7c1dd809e88eb3c543ea878a86cf0b04502832908ea0be42748367053d21be263865690db08fc0da486b898221a624980d890cf16b413a483987e220e2432c0151bea080c10286b7034a41ac196809a90c7073c1f08efc90c30aa47b3485f87c21c8242ec2e30119216e0c980ac8d7b0b6c66d41418b0205022fac5f502d900ce35e82ab054e00ca42cc3eb1cbe2bb2125c0a9178904fe125813e8fef3cf43fb4857842e070a368c3671dcd15960558565089d017606f801300b914ee29d86d08aeb004c2ba485583023bc428d86d090a7071c7588fca90a3386c501484d85be2042425c1a7109312ac21748478e2e408a41dcdd30be6375a193c3d3064e0f4241cc3ef034d1d2e5e48c8d186e334c097874a906b07ac36d48338aaa19fa416c2270b8a39cc2e946f5884e1bd2408c8110ff120261fa892d0d9d201e5888a50900b12bc00e46f587de0f3a216c42d0de9200e41c82509003069c11e84d9092118463d986108fff192c2248a948feb14ec25b47eb85420d8c14e47db85c6291c50986388faf01841e347d3894601b2197cbeb065e309a2e2c1fd03fe06920bfc1fd03fe0efc16281a482e7106c2e240bb82fe02ec0b947c988523a1208dc3d102360f3a069cf4d125a034a3d0c4c70ef11dae1f086ce82030b8c26781008ebf0b4c78a475b8b6609ea3a2c7e90e91142628483bb106d02760fa809c8e43013c38ec44300f109e6260883a84cf01240a6409b800a011401f809b04f2099a38dc5b317fd144e072851306da201236ac4c10969080e101845a8d7f41f4071878b019e05aa35dc4c70942188a19cc4430671193e264810a882311fc20846078c0e2662308c79b13c100c6196803084bb0c941958f14811b0234308810b16be1c54047827c811b193c3d383dd0122023412e464f8dbe38ac0458dde8c6b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a02289c51312a91fde81982a308e91f6e80884d28fab16cc6b945358b6634fa289c7cb0a3e0d34289867e8a4b149429a4789809624d2344c5310d111c2e06e88928dcb037c40046d98fee1e2a347ce750d1d03b607280ec86df121c1b7402d836600b2074c32301d116e620e86d8860f0b7c183456f84321c2a230c0e308c1145616f85b888c31454230417980a6038c2b781790a2a066236dc41d0ac518ee2188b2907a60f7c249881c8b131e242bd4355805a340c1aa85888b1b16c46844589805a403a1aac355073a06f225ec7a31bd61c5431d4355805a038467f41bd805a341202cc4db166a049c2498f6e805b01643c6802d037a317a061d02f060100b61aa80c300b212f40168589002607ac41a82a9151217dc16980490b1a130426d85091bee2f822c6c48d024e124c43045898b1a030a25ec02d01860aa41aa81bd00b217dc0268a4109821e34284820e805b016401680c3037a07ac7c28cd30e72378c6f58a8915660b4c1dec23710250d560de802d09790d3e49d8d92837b030c07c858d037a030c7b887490f4a07ac53e8f9f005a01640268c8d148213045f68df9106e2e9a0dec0c31f3e00b47cd40c38186038c1de40c381860d541de81bd12e601640f5834f17f635946fa85271ade3d0c643434f86aa06f41a780588acb16446b8435581860ef40de81eb1ace3594026856517863b6c39e83551ad620147ef8d6e8acb0ef45618058818706f44b981eb07c2359c06188b912610ef60de83bc89cf30046fc8bc8877b00b46b44321883a044a032c3e10dca1e943cc8064805b0ef436d839d0db60ef4016805901c2139c491865d010207ac190900889cf1b6c01683bd01c213247e887d503d6001c00480590bae11042bf858912922f0c026823717f6383c06484cb89ce1592190c90909961f6c190894c8db70ef4016888d03d6036c7dc86210db624b681c8591205522367cb802c877b0ef40168cc71f7515c600e8d88877b00b40708d66854b1324446892d07e900b64a283bd073a0164040802d054a01344a7884f041e317c48082a919ae16442b8494f8f1a2fba1dec94500b21e342c642a583d63c3c0a682a5054e1cf43a487f10af606dc55981cf04c60b6412283bd129d25de36d8c8a928b25cc02c81bd010200b459e8d6703d62514026826b069d251626480f9029a077c3a48441124625124bac0c91eb525ce0de805912e31e34666496f89c2359a3c4c7a50f621e223e3c7c7048925a633c84d292cb16c46bd4789888211b43c483d8929302a44848d7a8d9b3e3c56546bd825e1b3208bc04d022d15c60f485710d7a3dfa1cec39d0811250e0268bee9127213c4894405881610144494933904e0692498cd71124716446b649178a1a318a489c34d0f3e01540c5852f06d6277247fcea10f3e0c8c17a814e9087210c26941ab8cf606ac33f411780061ecc20e9031149a045a435c6791fb51dee00e8d988cc319846be434f97f637e45e1420f975e37e45f7413b97da37e45d3405980b204ec07080db1862304c7cf8c1e8277016410780e31b06013c09d834e8b1b322c7cf8cd089e3013c6c144bd81b63fca240c04b17fd0d3e0718f8c8277038c49140bf809e012c60740598b1a016409d80bf051630dc3bd8a41097a307c26d8948817f30d4240834f017e10242698b9310d6307a1a7cc3503d60d3a240c65d09021034278486b809238ea3bdcc370e8a30f2278c2dd0cba384c13d856915961b7c0f282a71bbe0de419f803715be21aa206c40d0816395a240c2dd029a24643a48769054e29246ef8e2103ca134c1bc833f0b6209143aa877a827701642c6820f0276013c27884cd098229046ca85911bde364209dcd830a3e290409d84c119163e3c2fb8f9f0a1201246688929178d083e2c68481041e013c3f4874912861644559823f1225083e2c684811b1624cc2c8825f0392361c668825903d637bc11f8449137e0124494820e89031204278c7e90e9213c2435c77720cd1d162578a6688ab11546d3448185ba07ac5448c8a80b301642408c330e8a30dc3bcca4110d6299a3a2c4e10926127461e87310c7f007461c4481986a01662c680591aea013c48b41538c7e290202cc0590b1a054c02780570cba1fa43b48745055212023a2c04f00061e9c1e187790982290464644818006154478780c5052215b40f282d907770d4c10e8e6d067d054e02c858d19160aa432e8b471696054c6c18a41098212041dd8bc689032d644988cd082a70aa424f81530e7a1da47c281bb03ce07943a241538f321f0c1e583c90902054c24147459bba0a4416c88fe88232d2c4a840598b1a1d1415480590c021cf47bc41538a8e148c276845f02a50f0e221804f09c2000c39084cd0f660f0c208405997fa01645ff474597da322c02580030f66110c2668185098229046448c8f191a1534270458d837a30c42c681bd12ca359a2c6c1bd186206f44b4858d0e8a16446b48d7114ce124c4b78d6f0802321a4b7c80512dd16364b481bd0b1a16443a2496f80b235922c6c969037a07ac6b8896f1ade1634643496f803a124c2218ec88e8b394c3a28ab292db0a544b5c6910d2a0b424b4cd67037b3a84169879f054606f24b3c6a71faa14da4b2c04f0d0e35aa4afce0707952576348821092b7131c61f495984ae1e824aac51f0e221e7c750834d0cfe) (ReplayFast.packedGroup 6 0x11c4f88dd0919727c4652403b80763a1245ec1f50f07012c3c147b58b2a26223c1c0b903a9196615687b48c8f10744af87828af7191c82444bf931e0f6c5e683e31af5119e64e87291751116e0b08038876f2b0c5e9434387c621c2143ca1f1ad908161f0883e8343133c465419780c2399a023cdcb0b62375201cc593032e00e41458f8d032e364425f80390b2a36546c18441120215ec5e487a5008e00d466940479cea1f3c78b8343008d065e2c984bf0072068414340a392ca35d2023c2f9002a16541018205034a07841969073024e065c051804685d314245e342878072165425f8679050e368c6c588bd0f9a336a143c4bf007219e413a84c71d420d341698904834316541744039876e35a42c983b7142601e42ca8d911b2a360c81781a11b1e00e46c982ab04f609d44778acb0e7e1c0c7e082d3155a1b1c0f1821708b6267201ccd8f1b0640bc25f80150c120d3c2498f3b007235da0d0cd830c961e94346865880730074004890b028612c42598427034e06840d18193068a02b401c82870ce90ede2c98a1301520edc6b285951ae2359c81b8808876f284c03c80a9097e0edc6bd8d750882119c06d854d14c2333a233c0a91aea16c406d8466876f165452180db202e0e746c583b7191529164e38c8a948709b47dd900b0a0240aa0d1c01d0d22068c1d3426d899209041fa87a504d9140e2818ad908d928de4f581e0946711040c24a2f809a2fea329c6950ca528ae249849d0ae111fe26389ce88cf09043d888bd0882333c66a8467029211fc77d4775898e1dd2441cbc31ae2220c6b7495789263bb232cc0db19a512fe50980e11426036c32c85931b2e165425f8d689043276c68b46599426038432c8a13015235d46c080a901b6333c72a85931af519662c98821143a283c50986591f8628744ab900a8cb33eec26485950cb109b6249826c904328745098da51b1a036c66e84c9054a134c4108d9f009a10c46054a298b2a35fa1dbc2a905be0edc6ee488387d607d444144bf9b22365425f8cd2944f1f546b34a1f8b5e35ca50ec9312031286e7f780ac942f131c6bf46599b0e362c6c68c8b0cb2359a509c055145d16a61f585a8941f164c03c45e58bca085227dc4fb2045283611385d093b7175c03c458f893e163a174cea1069a1e7c174896b13d5201e250880687d3037c1f4491593b6114a45fc1ef117d0c3e25789d1122a0c3a3b0c7610241266e00b899491af013c46b84cc844b012c112488f911e263a32cc2df0cb1255e220803c929306f467d403d8a1e00f44ab84ac91a7012c507407980f2342239ac989133501e603c8d030b6211044208d008e530f8c28a453d87c2145610a8deb07b629143e344bf899e14520d4c491091e06a40d5853d097d0b8626782e089eb41f4754818089a31ca414e41df8892077a11fc3e313c1058600a8e8e80f3342403c8cff01c205846828d030e6a2b0c613804f0b11058639a8d03088201e467f815104be309c2688cf704b208fc27a8d0d02c232e472a84c91a1e1f647724161818e3cdc07d81611a1e143c50b473597622404681465b89ae215227ac441098e413439a87d91a1d13462d884d11972395468780d711a63432268c5951a1a41343e68d0e88df043c78b82f90fd6196a1f4c4db092105961b784e50ac205921f3c2f9031612d4839846e80f3283403c80e31a061624024804f1bee309a03cca0d01c6283403c8cb91a0616c446c804f009a309c5f88df5002a33dc16d894880f32ec468180f901be284c67b83e709ea01e468543e7809e0134613884f17e101e62d88441163e00dc23e8c6d055a118c03c81df117624642a383e707d2148c2684a1381be340c00b8a13132a2fc2509cbb1142311040268146941f02e4570835a941b341468185b1121232e43c688cd184d280e1808bf093f701345f849f9802e26ba4fbc2db1e9a132425e49f58f4e0c3a4f8c44914bd241e4838a0a93df07bc44249ed87c2127c40e49e79e0631ca290c2410f4a1e6429049e587c2278624f87c693b7298c2ba49d9842a1b9c65f49d387c21f1a42cc449047e21624e7c3eb06c9272e1f587fe93933afc287849313f610524e3c04d17d927162d98bd2938701345c649c1809a3f6a4d6c50f135926fe24f85988003000450d80c48fdb1fb414849bd9a0e00b46cf49bb83d6222a4dbc5ad1ad526ce2d68d8e936316b469b49ad883a390a4d4c5b30b6237124d3cd8b009a30224d2c04d17e9268e0268bfc8e371c6c60549a1809a1a1a4bec30117e925ee4bd82a912f9267e4498d028e671ccc6c4499d946e2dc24cdca410a3e299c25f86930355265e1428b709327081c0e1499183c60f7c21a48b7916e35aa4c5c5d70b6240624c4ca410a3e06a24c3cc8b055a36224c2cfd31945260e2ca8c3e8e571cac5e34981847e16bc1fd478795921e1c0e1497f854237a40b3497d855a33f24bdcc6b055632024bcc5ad1af125ce2b48a1b1595253616e85be929322cc5d840cd838a03340e3494599aa323c2af8bca8f8f01841e443799232286c5244319a072134a132c26506f20d4418c87c6927716cc6c049358b662282498c5b10b663692491c5b31b5522e66788240912716cc687488d8b6631720b9c68502e51a3e17482f30d1e06941b6829490c301340278bea9003013c619423b8a3e29041a68ea10476)) (q (ReplayFast.packedGroup 6 0xba46c382690892287433c8a2b153510462ca8d9485d30ba46bb82e918661654174859306ee285c26681df1b790ba61748c370b2a164c208804709e21f34669461591e2360a278c4f11b221ddc6ca446d9bae2f9c4808dcc85d3164c174859508da30fc2368f2f101111b62ca8163008e038423686b685d3164c17445afa06a3342271c9231b150ba62ca82e9187e058e6d181631b150ba61748f2f09c515ee0ef8d8685d3131c13484c7008e287426682e905461e7a2a8d03919a1138e44b8b9284d3239c12087a504d111b602481f088cf27145e34411943a13c42694293899e0a4c51d40718f361e9c03843c79e06348a183cd03054b16b46834047808e283a134cd871b1627c46c1409d97fe16c460240478b2602740238f2f1876231c61a40bf8c160cd43ba409d813a011c619409788862102023c593008e09840988fda808f164c023809d012e02fc134804f11a909a61a980bf00061e9c2718d86817f02fc0a680a30481011e2c983c7060e027404b8011008e013c02582a509e1011e2ca80030f4e05343b482c904d20aa42a88291042e0cd47ed8a1d0a9a40fc78d8046881713242638cee808f291c00187a71496011c52f8dd484d309a449c8cab0f4232ca134c26919410f1e04e80a309a60dde0278d74860f0c1c04b859310d60d4e027804b1e462ffa0c2c443030902fe79180be860f027404b830709e224fa19fc9b31b050c1e2c98306862725e46ba4307802219e4269804f009635d4152cbff01522652134c8cb19510276134809d186109a604e85930262054a0f8c0031221063e09884d282a723c46b3413f936e359a099c6871b6d04c681b8d66813b164c0988133012e027479188611e5a134a099c5930262027407185d5009e17ac1348da08263164c04b809d0262038c35b8049029a203412080e30d6e01242ea90190b2a290428f8a670dca322c6c581ab09260aa418386830c3233b2098c09d012e038c35b804912d102760988c370b260274098839d1e5a08546f582431c9630ec60f844113f221842368595083230fc48683ce8263164c04e8615205e233204ecc35012e02746c1859300222654098843107a6124c6c3818f1f7504c633c8d871f760a946c2409d9b06120400189110cd9025e04e8c31013a04cc09f81f10b26013c0988153088640dc1f5877d042e025c3b341f1813a164c5e18f6b082104ce099813f013a1f5446641539b722332099c13f02a604ca09fc09d1acd04ce04e8d690b2a027444141318bd62f5a04ec467026204fc04e81f102662e4c18983e3067e038c28a433f8b262232189cc510b660c4a0f9c5930f6904ce5338493148213045c98c3318260f8c6f6813308160ff40d641f183e207cc77c831384821e643d284d318660f8c7aa83ff078d07ce5cc8b97173e26fc5c841f1972630dc61984e10926178431f413384f61cfc13a8e110dfe19741548fab1f0a2b2c0dd829103e607c41bb835306260cfa04ec131027e04cc0719049095e130404e8b9288cf04c461a41338262304c09882a90b2a30dc5c9895b0a1104c609f81310266119a246c44311ad04ce24681330b26038c027835b1bd60b247028443099a1304248850d08c63db44d44133809e1fa439e8003091a04cc6448fe117891236221804f01c615ea233c13f026222f42338449143d119e2c987f11b0e038c2d785c304ea094412084c10dfe386c3d2848d07b2124c23382a91f0a03d4011884117b122f66c68a411916130415482e88fe3038c2ea4777899e077a098c77702611f862d9898914391dde02784430c2a051c5e44615809e17ac1ad8deb0f42164c2ca8da2826304c46c185931b0e406430a848109a51b0660585af180904c609f8131178e104626982410f4a1bcc2084615889219dc6688fbb133510460fa83eb010700a404183d8826304c40258bff178e0fac2c98d870cf2112400e890b092629bc6ba41318c12360c0988bc6877716446c5413186b637ac0a687f10e7a04c209fc13f0c290c4e56f8950858f319c2c88c68827f04fc1dd841104d30aac02788cd0fd2154478780c50b661da401b82690626133436084c106a60ddc52082c6882304fc1dd804f01c623644ce413f943e0eec6c48bc70bae112412f841100962ffc15580e3132a005c66882cd191604bc09f896088230534269841113150eee1dd8615986a1dec23fc9011725104632e82ab0e7a1da40dd81b90d8224dc134837706a60c4c19f803708210eee23f805714920aac30a804f0fd2154478780c5119a1da413485b30b5a1b041bb83ba8c2b11fc4fc8a49178e33443f0866c88ff292423f82ab0c2a013c3f485511e1e03143b4826906261b041bb8353006e23342d982c796de0b1a30acbc7117a2ffa23fc65d055618542ca8bc717fe360c6c5804b08fd185602787e90aa23c3c0628769101a09a418986c106a60ddc01b833f0eee18542c14a4b86b637ac0238dd8949316546c98d8911da369a523c4490886373a521cc390d0a31021aec35d151522f61f588bc8ef7164c61d41338f361e9c09984e312be0f8c77685930f02124c3bd4133978e04cc50fc5931b0d282e2c98da4933b164c6d0413388923d52098cfe107d607d450583eb0b4e04c42a18132931f36944c4c5911b55257e2c98bcc920b2f34477c59117a110d61f581f50869011e2eb84d30b62) (ReplayFast.packedGroup 6 0x2245fe857109021e345f7858f0f4a1f0c0698c010a4e3a3a2b8c87d1812164436084d2815f02dc09680ae8113017c04483430847000c43e827b143a0fce2c884e287770eec50e4343809a1fc411f408991060cf40f7814714fa022421e8ccf046e114a19ec04d1ae902be0578422847f360c2408c8b0f1a33440d6c2db0992211c2c7418997da30044558bfe80c31b5c3fa405f80be2e3402f85bd178d017e02f806117f62ffc11f8405035a0ff41f94061867a017c0c48c8700c204c41a185910f260dd62a58d7080c3018443a8d6b1ade007424988b883130f8c1ba818907c6000c1f981ad0f360ff421083c91916361424984a30ae10dd61f184d3031301342408c8b0f1a29040c48cd0867b0cf423386db06ea2e3a36dc46706022f1a19ec33d00be1c6c11f8bfa867b017c19e8d67069f289c36d433d869e0cf21e2c93b192d0d3e0718a1d0b22138c16e8352867b038c394423f84f61ca436f875701be41545f7418985b6130427d405f867a017c6008c8d17920f8c11f8189080a360a0c4cf250312124c2518421069d08fe5e483c110f6363c2a688b880bf0cf402f8c87093e25ba02fc05f174e127c2708bc680bf0f8c11f83c5093e27dc40f84e114de3c942608cd1087a017a1e2cbed1fa60f1211fc3e3047e27845f6423f90f608fa1e2c3c11916323c026841d0a9a000c3cd83c4847f08fc1f183c1191e15343e3406180c21e3a19ec33d180216f46c1433d867a127c49f846707c60b947ab881f1e4a16bc21e84c100bf120402f8581122924fe19e849f127e22e45c6493f867a127c45c85b9178d0cf65f68c97067a24ee2d98c8a867b0cf46454939893e3c9249bcbef0336334243dc06110f524ae6468bc910ea364a43dc78f10f633cc5e44521891a1482491cd750ebb1234619434397862fec1a18d668e4b24ec6ba428d809a066c392828d0eb9186e26d8b350c36192248dc48109a5236e6c988db19a5239625a84808d3f1a7c472433d883a0cf2488cd89022e301a486c04d06b50d4e1a989de921733440808d8a851b1d2414645219872106c29048fb9ace38d466848e79aea11046bd48db8202365246bcbfd009630ca469c2210385233e11381c291973fb43c948bd8316004c090488d9afe24746bb488398662ff43c48bc490d730cc6bc819d1af5203635389e912ce071a24acd8b1b12360c6ba849d0929021e218822b1daa3ac42e8808704251ed622e8cda8f43335c4808bae88ff11fc61d477d8b5a20223bcc28504251cde1f587368eef1d9c2d6833f0a9236723bad02f0b6215246d147679b0615246c5474f986e152461f474b978e362c8468cd08e7b133c6684737817224ac11841119b0e044461a46ff9bf20fe2346c78d19ad054e0a98c308cd323c461b463f91e2310231bcd9f1b1e36143078c38890321842408c348c5309b466645c3833a361a2c7c7490ed2415227cc21709f114962c98b7080d30384034445b801a25d20b9c5ab02e50d9e100836686af0d5c29243e79c9e26121eac0db07cd0ed64d28d32867300347bb431b9b62022a0edc03919f503fe22d808a808f06cc02340398072022a05fc0b10e95016606f805880670c6c01940a189421662013c027184d01a61a680a0804f03fc68280271a0601a412b8443119a0c1c1da8d0c81270b7448e883d0eca1ef43d180bf1c41009e19c802701fe022c4a44027811633dc19c80271a06095c6858cff1a1a131c3d087a30c9a182c3ec8636804f340c22182571a16076c686402589820b4c16486ed051e1bf405c802507aa00a401381cb025a246c049402585a6012c16486ed0172234c04a81cb02fa19a401244f18f86034a19cc0790b220ce2034c443009e01a4687433981fe13c44cf83391a0a131c4ac85f918dd13c66938d230c1e34b219ccd211a4a0ce4695437187d61d3a170c2dd11f503fe170808b01fe095c1b8446f81c615da1b8c46f060e0dc467b446f99ee340c278880508dd13c64cf83719a060dc4237cd0d1a1631b416e87f90fd21da21b8c4af06e103fe68180ff12aa33fa07fc99f01fe33fa170cd010ef2095c4cf82e086a71b7c038408d85ba133c04642e19a1a34041f0860d05c232e2174c5b309190b8606f851484e30904267894684af164403c41b1899e380a0b1c50f09fd022e2c98079008f16540238163011606c44aa8f4701ca30cc61a872908262e4c7918bea8363164c12b808b008e058c07281b1183e30ec237847e84af022c2c981b11e5e09043d28c3f0d1a30ea0d8cc350117164c023816312aa022c50e81050982239c278410585f227cc0c0815d04e1022e0458cd70116058c023895519d6041426081810a1a12e4668410584ae06c207fc0e50919022e2ca804702c6039404589551b162874246408b82c6022c07f84cf1262239a07fc955008d022e17484cf02c6361c6c68c8b08921a6c17087a301fe1c540458353020a04bc5e342e9808e25540b1c163186e164c174440780a61e7c0bb836d13ba0dfc39b42e982c6360c81788ce82c7058c2e182e9080e260a2bfc44111e9101e4578c4085d30ba42e181631306164c02387cd11b6308a0acc409081a0564203857e85d316540b18c3f0ef6170c0b182e90b62163c60945c3986a058e2ca816284d3164c66b416384d2164c0b144f19b1a170c6c34269898e13342c984c70c52))) (q (q (ReplayFast.packedGroup 6 0xaf40728577094e2124037819f034a08840e1828303bd02ce40d80cb01ca02cc6fc8b5901a20de4286814b1daa1a2c0f18209057a0bb413c834713e60b4c2b485af0e660404271414b82f2116429081b081970d34533851f14823ca479588328167206c07281c901661e340aa8ed50d1608ac0f18a072112287429e855707f502ce0e480c1003210e40658ed503c6108c2d784670e4a02cc27140cb8d160af476a825d045603041f8859106ae0dd40bb81a50a36074c21580cb104e113c0a5443988b2108e07282150dce14f46448bc5197e333a1a0cbcf17a2211407742ed9afe333c3318d7c8363242c6c441799afe35d41898ccf036230ca0aac4590a7a116449140d190362d640728df902f2420c17683f1044203443c582bd04f103461a08155034a034471743f181ca0bdc0c4438183c610921bcd07d1e5613d20bbc07d1d0a05dc06581a486eb039415087eb02aa24ca1abc0511c0203946fa881b20fa420c7958a390a7e13d4412807c8297052c058431f87b60f741f08837172e110c5ec428d9092146411e88390851077e06087c90032212c26c8854833f03041a381df003101be23a82b9057a03942bb84a7109201bc0d282210196070c3e48277109621542ad855d016101be23a83a5140e01bc0e1407585ee135c0cf406f83ee01440728577094e11941a3828d00de01d436c884b08d602c2146c1f701ca0d1c28d8e9a84f306941108992841b1a147a2886683bf0bd44f941cb80a238020c4c347054105362518618822320144e884af07a238ac1f8820d13e902be2678810813319e42c887768113362c2d88da2800309e40128089000219e42c88777009621f46c586871b3900060448279004a0624240845d10fa000404c859119b61b942714099943a1b942a840018312120443e845d000233441468cda800306242408e2b0f8a21f400780db013202bc3a78d8b09c6000439084cd0eea0b4c1ef84c10b7a0f3c08d8507024d0266240828f0dfa05343a4828d17fe30d400082d30b2204446c381cb03be112418f8098851b1204715880f0f8a16d40d68591013a2874797902f192215c40008da1055a2d8c250861905b20d5c7c44189958605443c6828d08ba21f44968fba811309e404484811c5605343a48769142a06240718071121e028a0c4c08909020dd413c4089804a2b0c13c878d01120cf4522839b031201347a88d8281130534044858f199d0dd61ad8375011338ac1bc8c8b0112360a1bcc79b0f4e3db21bac0a306871644446427984f609e4240800284f3009413d827915861e34715828d8736163c3d287c301a630040268d8284f30a3413c84810b350a3619e859a84f309043d28e350b3625cc1cd82d304f212d2044c3e11271017e0308cc280972b0c2404025804a2f0c012805f00962f145d3828d01122f3c5e382ad138606b448c8904851b2e345e4854917a216445e6818f178d041e5d0878d1721012e012805f178a012c08389c3178d041e5d3845d1c560b240a68baf0f4e1ecc38287490ed2037c1bc85d517a22f3c15687f905a6164402c81071726122c5e3404b804a2e3402f8bc517922e9c146804b17260c663c684bd175d0a365e48bd308ba2ebc3c68b930c1e2f1a0f6ca070385063e02681ac8113201421c4025811200946b38bfb009a06b41ad8d6d030f16441ba41038b22063a044c025011102be6008549181100a63468081125e02ba012c029090211740a687490ed20de40128fff01890096240810317fe33446c58c350b2200942bd41038206336c6048187187d040e2c885eb020506b622083431175040e66b8c3b030e3012014c02902060c6452281ad0f1a299c14681ed073501660098058863305343a4837908ba1e3466887b50b220c620f6c2ad05b6124c3db4187804a13320c2c1ef07d61e12081c10317f6289c0c24103884600a424080810f1a0a341cd82db148a1fe40818757131609ea081c2db0ff204bc3b28e791bc6408c0818ddf039e153c1c081ed0912061a1cdc94319a10a3666c8c07051a36221a1c419073508fe2878b62844b1e3462f41479ae6289c4e48d66805300a40a381d597f635ac4d08d66830b0c046b34147868600a40c240af9b1e323c61c888709e100ae0a6874905921bb46018cd5028e07bc4e783eb0f12277c576843d03aa00ac26080af1871061621c8185035b120411f878d138e013460081ad17dd061600187b310fa10e411284711b161ed460481850f1a1d3a238c59112d108966018d8f1b0a15241ce8d9d19aa164433c8224887312bc4e883d108e210e42bc83f88d531a041cb8166844b1e341128c3889e31e3466a44bd85b6132425e84f10b1d0d0e014805f1af235d44d18686867b268c6ba402980520cf4354880517f635a41a181f11ae216440a18d6d083222ec6b346ad8d5a14b2354c02917f60cf43f8833d005235cc6b4834303e235c42c88d6d118a359a1a1c04d1acd02be11b82d3015d0cf6014808980be3592014c05f011200a4402833d068608fc5f68c0110c21e344438bee867b00740e4800310fa1f142de8143067a165a2dec01d096212cc40284930d2216442968d950d5a245c2414571803a16440a1833d884e1aa41d3402997fa0cf464482c9029a1bb43a4888303de051c4e783eb13be2bb465f8029087a130401582d3046e02bc667408980be) (ReplayFast.packedGroup 6 0x17bc2e383ce81db0ae4139829c81a7038400f802b02ea14ac15c82270386078c00c8591071603b40c18ea11e6e0b4c0e787490f4a1f0c06989368307360c6c88c0114222f22076c11f0dea064407682bd03060a5c14c80d10d561a043248e8104dd03b60e380ed044d064608f8a2102ea03420c2cd951b262f242c28d7683032e3460389ef181105de5108ea10f3e0d342fa82b907220c320bac34905ee0a82015c01f0f9600aa0b9c191174d00ae00f802b0f3d03b61a482f7053501a61a482f50efd00ae00f82b900560af4034827903023a82050c41f0a0501a60348679005603840b984d280d3007c15e82b90b22028401581c91d4201a416986af034a0c3410389931226003c10f848100860f7c076814f9916362435d8d8a81db1204076814f07ce21bc649414f8902134c2d686bb1b3503b638e8c3e8143028400c833f0056006410a8de3003e3a8416980e11b2207440a88c368143007c75082d300320cfc2c880690d42364c31a8d948057007c75082d3014200ac0ba82b9039203b433c80690b221abc110830d0386053c0f18f3f084a013c6c488851b1503b6050801f1d420b4c45940a1974e007c75082d3108a05d4151817709a62f1c5e78bcb01422f34250824304a215a420186170dee1b842cf8a3e8057007c75082d300562f1c6c481ef01da1092015c01f1d420b4c0c2802b0cf222ca015c185003e0d3475082b9057a072429b80690d5e0c3407c8913090200aa0c8cc9313de3252015c687005506164e1884282ef211400f8ea105a60d340ba82bd054614dc03486a102ee0d042508bce82ef2eac31a8bac82eb05d400c8177030a360a0bbc33f02ed061600c85911b1e22fc6c84181872601a20bbcd93030a36520bac01917910466160829f140a0ca4368869d0af204620b4ce77028a141c1e9416391ae35f435d8d7e82bf18bc6048601187d0576006820a810b0f3c0b483d2803f00640ae80851b0602a400f815f02ba02146c48c8b0032360c4f284591daa1a2c11581e30a8217c43df83e11195057e0af80850032360c0ae8c8b0152058c0b9c1510901058e24f904f0591057e00c80851b0636240ae8c8b178e127c1f182e51ec221e41888cd10f36362c260800305fa2392042c4df02ba057c00c80850a5213820afc01902ba40746cb8d9302be30046468d9302c624ac3e9824108321fa42b58c3682c7085c1158d8f13fa3bcc0b9415f8032077c646415d810a360426f80191aee14a42cc8d7481570144064800d04a602aa08fc2b91d5902ae0c880aa814313fc5e7408589be047c0428b3f08b20a2c0508d8d191636246c284a10bf2052c26482a31f8e14aa050c11f010a2cfc22c80a1024b23c413682251825028608f8085167e116405081cb0c7e143c30784ff1879028608f8085167e11642048cd90142337208fc085167e00646c78d9708b2015c14586150c6230dc37981cb19a6047c7c684e6823f006465f8c8c810b137c0428c8b0032360c6c480e1024a2f1c0a88481023d04960428c8b0032360c6c480ed023f1aec6c5859b0b222872076c0e1191600646c184810f1a334407682a30a55021600c808501c2054408f848103e21f842cd411fa03a19a2042c11f024a325c1e28085044a183c6094125824a1ccc1808c06824b047c092804d0d7606b413e8e37047e263a0aac5911b49049638d81631815047e00c8bc9203a00646c98901030a254a076c4a10c5a3e42037ceb51d7a0f4a00cc06f02f20064065c0e5069a299c28f8a410d7e3ad40f64019833e11d415c817900de03942bb8eb50956006406586f510aa05540ae824c8197067c40d8019019605e403780e50aee3ad408f8a1d08ea0a8c2498e77024a1d2c0ba80ef0f4232544d3855f17a1032e23a82b901ca15dc25583f1044e11ec213865b0a7500660cf8475054601bc07285770926206c0e480190166165c23a82a301ca15dc249881b0e8e03b4123815e816702cc6c4401988b2067c23a82a301ca15dc249881b00322b0c0658d8911e230f2065c45904ea1c0c30c8a43091a02ce6c6814b1b0900660cf859100de07240728577094e12ac23a8179019602cc0d383a5003217f4358878d0f0e17bc23489ab079d057e0af8175980e324c66c8bcf009a157a0afc177009a057c106894482bf325c5e9855f19b905761a380d0824b11d415c80e50aee12ac0aa8855084e11ec092822682ab1e3423a82b901ca15dc25384ab090e13644bf81a7068e109c113847a823f03942bb8475046a0ae425384ab103605e40aa81a503ee0d1c0b3851b034e1bd4213811e824b07dc17a81248033139400c40cb8ae605d453a4019874a3a9c0c08855113605740af80cb0031091e0bc847505720fc40d280e50aee12ac12383ef0cb620e2126c0e506de1afc0f6c05512fd074e6bf8ccf211a2f120cfc06f033e206c0728733122235f2065c44b0195067e03780e503a6287429e819e83a703942c881d30a7a0f1427187bf0f2e1c0c3fb41df883a1f4a0e9c7251afe35d410a848d0a9630cc0a88bc4833f35ec6ba833d11b105e615e8e7e82ef302c0a58c0282ab088c844414b8d0a16ac401411f879e376c2e640d1834a089c4c940cb849a047c05840b3846607b2037c0e50392014c0598577109211d425382bd057201bc13c81f7068e05b428d88390852069a037c4750572)) (q (ReplayFast.packedGroup 6 0x8ac821806c8207007c0528021003201643458ed500ee205419582cb06d60d8c6bb8ccf1afa13fc286805301b605aa02cc0a5004214a405b8059014a008429482510482381408687ad02050436052824100b21fa46194059814a00842948059016f0cfc270831280b302940108077003e094471a8e0500b2366c6be87dd1b25016613a8e1104a238143828529055a0a4419a8059079227f47b283df0cce1ee202ccccf1aee263427f402180ee029400f847d00b232240108ed5045620540f18c5f1f82213c60988c1192216444a68c9480430f9c6478243083617847258ba70042304c6fc8e351f810166052801f00ae006408685b50d163b5411582a306560b2c1b1836d00b216cc2d885d30b9e106405b811b0e661d346d0411b894602ee1e5879b0f2e1c3c38180f70176053205bc9650e9a1c9202cc01f1daa078c02c807708fa02dc61e804f088613342318a7d098214347db8490816f007c34580191daa0cac165836b0456016403b80a5102a09ec05b84a3000601b40248ac4821b016403b80a50236043408fc31310be3cfa08dcd9b11a230f2086ce3504821e6405b89fd02071fa461c40b788fa3ed43ae4059803e00640e480590d163b541158a3d06560b2c1b58103140d016603b80a500b216b418986791b36128c2c887631b39016603b847d003e38d402c8cd91f6e213a02cc0a500ee0ab47f582d305ba09ec3878059015b128c4e940599afe01646674077803235bc64380a51aca128c03b87fb186101de00c8d6f190e02946b2801f00a202b43458ed50456078c19582cb06d6040c03b8bc3016e3d841f18e86815b00646b78c87014a3594251813f116d02960e4801f016600640528d67130e322c0568d83013202ba059c11f007502be6c484a101661dbc27f8275066a143438185e6815b02946458d890032359c00f80ad015e00ec33c85911b160b74170881101be1cf2057c0ad014a322c6c480191ace007c0e4811f11f219e4668859105b602bc6c540ad803e00640528d671b12322c4c380ad186a00ec6c28feb0ede23ec16e83351b162cd424980b3101a170a056c01911f223ea052c01f015a00ec0868125014a026408d815f9c6a23c45ac8c1e824b0f9c4788c12814b02b4086801f0076049408d80a50cf216b479f85911b36110c6ce82e11f163ea2052ce3511e225cc60f82d305ba029461f828d07d1046e056810d003e00ec08d86790b5a21142c88d9b06e23672092c0ad021a007c01d845902362d640af411b815a0434478897308fe0b743a1410d803e00ec00c810c80773b54115843100762ca2086c13f02a502b600f80190392047c0568e4f190e38d40928c5f11f23232056c1c9003e047c0288163030602640b9800d019237dc020811b1c6a25cc13d824107be0b7436f87a507b210f42208e0f015a3efc11b810d039a078c19c41738392007c08f81630f1a05ca0c1c1630392007c08f88f9158605ce0b981810cf216b42c88cd5211a36720c0ce3512e61e8416e8fbc82e7211471a8bae82c7072400f811f0032058c6b4813f0f1a18a20b1c019003e014447c8ccd02c6038c6fb41638032007c0e48087178604fc4ec415f803e2cfc22c8e3519b2337466a82ad0296124c237411f845623ac043410380a23dd2069c3b3147a033200fc0190002359c6438bfb1ade013400f8d690d76040c6b8401f803200046b38bfb009a007c1908d64803f047c00c8001004a359c5fd804d1ade007c3728ccd1c56206408180d31ae1047e00c80011ace2fec02687d50b35034e32689e2803f006400081d48033007c3e5801881870374069402b834a17ec50640198186007c015801902c6047c0b9868b1daa0af410380d1069206040c180e105461a24150850d02bd060e07081908303007c015816302e6030c76a81e302ee0064294859105da06c427088da82e7038400f802b02c605cc0618019023e28840c880d1069214c414f82a10a1a0a8c0afc2950d0614a40af8b13095a3f8c6c44177823e03740348a2101a105ce00f802b02c603840c8811f02f20344750839300d20e3c16981c9033e05dc24080050702070c6ff8f5a82c7058c015822b1daa07243458a07050a174420c828301860064294801f1d420b4c0158ed503c61a2c151822b039e1d240c08799079632220b1c1730186058c00c8529003e3a843cf834d05a6060c14a87ef0d521434256809d014616e43954183803e05cc0b180c3003214a479b8183067a3d3c1cd41838a52134c0018921014505ce00c818302c700ac0b18ed503c61a2c151822b003e030c00c85290392281c1418591030a05cc0c0cea11c5e0b4c0b781cf0e8203da0b1c01f0b22030c00c8529039206140b9818102c605d6070819e82c712040a7889f02c5034e15c866e8187072406980c30b2d057e6c18d951b2640bc07740c38056030c00f80e102e9030e06181ad039200ac04380d3003e00640708ea10f3e067c16982950d2602142e581c303c6073c0af8748818706b40e4802b010e00646c180c3180106b60e4802b010e034c00c81ad003e00ac0e480e11d420d340cf80ed05a6120400184250f8a078c0e18223044e1a24357850d0cfa120c2e58830835b360c6ca8c011792152c486419f869a2884297805502ed05d608f8a2101a20d243578531054219f41c78e810dea054428e84511072) (q (ReplayFast.packedGroup 6 0xa400785ad1c6a23340838225024900a63f8801e8033003c00c8c86801f000402c80290456007c036800f039200944a680b31aea360c1f0849f07761f1a012c025020501b60008029045601644a6800f1b160164000802904561a2c0e4801f0b22040c03684db07d22cd406f85bf05a6186c83b855907321aca036c00100520164007881519a100a60078029003201b403b808d013202dc6c180931b15026600c8767011b04fc6d78db5098e20242888dac80db000400780290132016405b806d1b1630d416e808d19a23eec5ac8353178d02de18984991b7d026608d8077801e00a422c821504f6378c3ab8059142a362a014c00f0052164433c80591b0e35d46c283e110da30d403689e11b0501b60078d75000223e45618cd10d2e2f1a02cc00f0032359a014c591000219e4007801f0032361c6c285f3033a24bc61a8bc7042a23ec02880c9001a016401484ef032a08dc50d4029817608848008278804b1a443458ed500da0b141618207022609e2007c025003e000401481c90132003c03b80b702071a443458ed5045604442e782c30ef102de33c88a70cf235e46bd88e71aee17cc33b85e5199e21ac3258973046e1e94169881280ef01dc115854d0b2225346bf84e11b2901de03b8731114e363c24f80b680ef0c4c1a18214801f0264012801f000200a408180770cf20434561825f001e0f843908c3b0e4e30e2007c1c904b235e461985571af6239c1d485f3199e28640078602821b007c03b88a71af22f1445f8d7a82070264012801f000200a42c8810315860434073c691003a08ac07385cf095217a411e8c62821b043416e811f12e504366bf8d9d087630fa081c01f0b220724036810d11f2051c42281030625051e45388010b3504360e9873102062f2a04cc025000200a40e480b3028e046c04c815f000200a401281470236072405980990219051e0e4800101660094014811b013205342c881c90166051c0a98c39179621646cc415391e204945c9414d828e23c43a74147830204ce00989ae82371d1400f41118d223b5411580e70b9e081c30240778d223b5411589970b9d01b6348868b1daa08ac2e782c30bf6084a020c49300d900960128001003201046b283e10e4230c456180c91ad2127c7a88a6f199a10f42ba4041803200945e181031ac900960008019039202cc09f81530002007c00c81c9016604fc020802500a237dc6b58d6d088217cc5618d6900b208dc3a884c91f2d016600680c900a2132c7074041800200640e480b3027e35ac5e1892f1ada061c10a40298082000403b802900b200dc08885b30236229c28785b3003e30cc5a28801037e110c1dc8d79094a105c26284c31daa08ac249849b0f561ebc0f185bf1bd6378c33982d905aa08c40e6833707ca08e42c34059805201dc02081110b66229c61985b308fa016417441119882217c6c0402980ee00a40208001039202cc22c815e80ef00040148ac30082044403b8d971156360203bc5b3023601dc2d9827512e6166471b82d3093e2a3436a8cce8237229c6bb4111839202cc22c810d803e009402881c9016602ec08684bd125201446fb845b0706335c4c88cd4821b363c6c8821512e638d422084771bd60b4c1de8cd2815702ec34582c5015609e2014c10d0082000401481110266040c08d4133839202cc31b812587d624bc3908c3b0b221d3a088cbd31726183c5e44029821a0104088802902070f8c46f84050d7100a6020810d022200a43c6810280531e3402081c9000202cc04c8e3519a600a42a48fbc8223119c4538bc506322f22086c0410002007c3f8811111f2046c08683e30e423d1c35c411b90022f144798c328223040c08681110d2e3372088c3e30b661ae2086c467114d040e5e28ccf197e1bcc2c740418082006451388a6808300646b280010032289c02081c90166040c6b48b590c51040e00c8103009e2f0c6188d69110e25c2081c0030f661f1400c8147003204ca020c01f0a4e0302012c00d0192010402880251dd60fbc41c83a7085d009602980c9001a113442d4021844e400406840018032000400c8d670032000400c80250042040c026841d117635b2012c01f0032009405d8111021a1a4400e8591204a0b1406883a502271abc10d867c821b008400c834f17f5008608680208223006400080191ad6043400c8a25020601340898d64821b043400c80011acd04360868111009a063c0f8811b003200046b6411b803200042b24111803200045fd410d80320004081804d0006043400c8025003e04446b4410d8032289c6b487b30f4e0c3c00f410380322fea05dc209140102be21b8b7081070fac3d286f301050296249814a80ef132480f858e80db110c7ab40599c6a3ed2010c0191ac9007e00f80590d16006476a832b05960db451e80210032359c115894d0ba6173c6c5842b1da1016600c80211ace261c64580591b0602bc33c80a50b22125202cc0190042359c6c48c8b014a35d4056867900b2037c2c882e11b1501660108019014a35d447d86790b2206c2010c0a5004214a402c8c8909c2323202cc0a5004214a400c801f00ae01642da868b1daa08ac151832b05960db403685b30ba6106403b80bb09c2364a03bc01f00b208ac03680a500ee25944a6890e80db007c0528021003201643458ed506560b2c1b685290206) (ReplayFast.packedGroup 6 0x40601684e320120c5206cc0b701761644061802d192e32541e288a91915030e0008c6c816f164c05b8d370b2634cc2c98591015602ec06185ad0efa233461640c38b2634cc2c980b7017602ac2c880c31aba16b42c885930f1a09b466440c38b2602dc4d880bb101202aa05bc59301b233dc2c985910186040405b8d528203164c63d40b78b2602ec08080c31aa2128405b41018202043405540c3818602ec05581030b26041c4be410d803a12cc34884b10a5a1ab43f34107817602ac20681f0820716442c98b2908620f7c1e98493103a34f2080c0bb015616442c980eb020634f426381011782225c20689ce820703ac05d80ab0b22164c0818d630b66183c1368c2d20420542081c0bb01d602ac2c984c7020213340ac8c2f0f1a332a080c5b31011036606c80eb8b2634ca06cc5930b2234f405d859301b223b4614878d073a330206cc0d90176164c2c880eb1a5e2ed42c88593069a3a841698d3d07d6131c48340eb81d635146a38101176d03ae26f80eb1ac2357c0808bbc81d703ac6418c85174a040626385b30b5103ae25085991ac61aec20685da81b3164c06c85ad1a6e164c06c8535017616446978d3d02ee056466040d9815602ec40480c28177164c69a85911b2a02ec06c802d05ba20d46508935196103660008d04817700046828d69005a40746cb8d8303d61d6c2b4873f05c6338c02840ab817602ac6bb40bb815602ec07580d9005a3602075c0d90b2202ec0558d7f1aea07ac2d9875b116a1a7c39f8d6519be014206cc0d90157040405d81eb005a03ac055901d07c2222a080c0bb00023414075c0eb017600042c88d0d01d602ec0558591005a138c1f089ba81d702ec00080ab098e1dac1f0883d103e1e742498e1b0dc203ac6818893003a0a92075cf7903d633d206cc0bb00023402061c5910b2634f205dc0bb0b22164c06480c3017616442c980c9015634f478188af092634fc00e87311a6d03262c98d308187354c3e88f028177164c69a40ab8b22164c05580a10176030c06c8001020e000424e89e703d6127407540c3821a128c00085910226009c0618d270b0a1d8c0808bb3197637e2061c001023d02ee6bb85910b2602ac05080bb0cc2030a05dc001193e346c05d8dc681873224263800120a2207454d87bd087a378c0618d191566188c1f58237011e2f747078c32818741443dd86e30f7a1f0426380010176247441586271a220a8c16982e31dc632f2050ca230142352c6a68c791a92032474a8cf90f760acc7fa40a18142356c63e8d590c9a0f843df87c70f261e5c3758703146a1684415861303c616dc1598d551daa076a050c0a10d961efc3cb8e3720a213846a940ab8b22164c0558001144603240618c8118fa320c71488950f2d030e2c98591015603240008a230186357c7818d588187164c2c880ab0192000451181031ab619341f087bf0f8e1e4c3cb8deb0dd61c0c76f85a10b4e20ac3098cc50b6e078c15182ad1aaa07046a182290446030c4a08ee28207164c2c880ab0192000451180010b22164c71487971c6e414469e40c98002288c6a58d4d18f235243268e95098e1ef43dd83f51bd61f0437188370c4e2a6441586590c262ee416982a31a82197c756829b1a9e071c0e28349059d02ae06480ab0206043408d8113023f128c2c884e1078d046e08684a302260f843e381bd1a39044e15984a31de904366c98591093e0f84270881d1ba1040e2c8810301b332d465684c714120362081c5910206041e6388caf03d619341f0894b0b4e219463287f30546141436f893d1dc5040e2c8849d13ce12742c881eb01d703ac77a8f4f10c60a8c1558c6905a63b8c64d40eb83d60f840fd40c9991235f40558591019234546e08529080103262c880c917e6346c35d804d1a0503262c880bb856600b425081eb08022ab430f8dc90e76386c38182510cca1862055c5910b26288c0558cf91a96353463c8d49016f0acc07540ab8b26164405585930b22288c05b8d5f13da356205bc5910b2602dc6ad81db0c9a0acc58a87be816f16442c983e11dde34f2055cc8118fa3bfc64140a59a96353463c864d055a1fb2050cf03190502665da84351a6d025e0278d32812709b45c3408d809a0864050407790820ffc2b14035899e37ac3e085df006901b60f5839e80cb0004013884f18da221c65c406381ca07a41f186ef0792124c77884c11c821f7c169879d208a3c5202ec0e500c9016647f891280a307ac36488a0805700b4000825680532cd426d818b00b9008615180a4803f318c1c68c46803302ec010400f80c60a3a000c00f191600a400081c90166003c00f80250032016440a80510056322403b85b300d901de65883c3183901b604b8c1280a3003c0e4801f000200a401280b3143a32244638c908057014434582c3058a3b5405980ab140e0e9413b82830056202c20c8ba118c240d40cb405980320004014822b00b216444a6806c80b3003c02c81c9003e000401480250166287464483e110821c642218c1680db003c64a40598032072400080291daa1a2c1158ac311f2281c1418e85083201b44a6805880db006400781c9003e000401480250166287440a856318c10166014800f0bae20541634029801e322c0078c8f001e00a43988c888053003c6478001003200a42d6800f1c6a08940af40298032))))) (q (q (q (ReplayFast.packedGroup 6 0x1960128059020e00342c985911a6634f407e8d3514821d142608f8f0a110166012800d143a164c04e80d9078a1ba41dd4025801e05040128a1d02621e7c7508f3705d625b2012c00f004a01940138059133d0196007802500ca00b40334065801e0094032800d0036003c043809d03d2036c3a384e300ba0ec41f5854b0e4a130439c904903721ccc151875f0b91021e1ea808a80cf003c4aa80b6804b289c67f802d1d49003e007801700ce247a007c08700020274033800f0282036c006801b0f1a002c0668c29014a147c5208a6709aa1364060811d136a009479440a5813a029469a408780020274033800f0282036c006801b010e002c06683b50546030405585971e6e34bc7c48335024a034a060ca4114ce04740678afe814b34cc0a08d3102360302033c00100ce0294697800d013a0124002800f0282036c00d80cd054603147c482d3066a034c00e8c471ce2056c09040d3819a034c1658213105d04960a18427034502960008067013a014c06d8a21019602ac79b859680cf019c0ec806703fa0014007814101b60294090818d044e17140e3836d0a4902e62c98b68814b019c0298005001e050406d800d0036051428384fd025606344164067800a003c0a0882f038a070c03482270b2607841c48a1d0f9e04da007c00f03fe0492007c00f01b6014c13980051d62085c02a80490002019c6144095865a0cc40e240679a662fd400680b906b6019c3738419083a0ff46988095079e05f41ef8760801f00040a0800d001e078c0ff832b064a0cc434580a51852053439b8bf4829b00340a0868b000205345fb40a581b622f2007c001024a003c04ec5351a65003e006800102823b5409283b30036054c0ae800f02fa30a4699800d17ea110c04a400f801a006c1d981411daa04940a9815d00020ed41d580db0bea0cd41a6815f02de14e40bd85451d7a3ad42e9801d14ce0f4c10b8a23001e3c9c0068003014a1e6c776400f876a0034797809d0172003a0afc0db02823b541d585f5069a0cd40928001076a2bfc0af4163864641c20afc1c5054602ac7c4813082bb114c4e6880a82a70ecc1d1878d04a904961d983a3002e0bbc0f08593024905361f58782828319e42c981411362050469941478ffa05fc469414188b2000401683068273133c42e40af815e3ca424740a5814a3502057c48f09223cac2aa400d801a02bc000802d02722ec4000802d19fe05740134139801a02bc083c02d0002041c68140af801a00040578139143a267c02e8a2707e600044cf8835078904fe3c68026815f02bc09cc0ab143902be50e800d0002267c1e287250b22138c07185d50e6620d42008a27092641f41938ef081133d6c2e0814106bd00d618d82ca806307f411385c50d2a2dc2006c00d006200d40448139027e02bc2c982f31d42287209fc5b30b62282c4aa8038827316c44af4089806a16c44af801101fe08047488ab10b26165476a81c5143a022481b809d05460134464903900d2078409c83a3026d04e611181258f1a096a034c27305fe089a018c00d006200d62c98678806300342ca8bc70b26362c50e8031006a334403480e5191600e46c187cb040207144038d8880d328746c580311cea01a4057c303044e2ac2034ca1d006208ec01c403582ee01a417c87cf01ba00e404582030fd613443728df9045e02bc0d440319b0e04c407f8201038a0a8c01a8cd11daa2ac47488a1d002204943b48ddd05a607847dd86b7013604e4018813792ba0b2a092cfbb04cd00d616f80350c49040621980bc801b047c5da8d33001a34d429a85ad1a6e040469880e782361382060c3e104621e743d18e051c6e411c241400d9a6616b469b8535023e2ed40808d3107c20034614901104621e7470286e110e22fd406088d5004d03060738ed50b2234ec0f18a351a7900365da800d018234cc1da811f176a0404698832117e904060808d351a6614d42d68d370dca16446608d3d099e2b0c2668c28823f34e42d88d328237124c24e801d1a75044e3fe82270386071c16285c4821b000403c80ab00020364086811309a6009c00680c113f5044e0008d0117620f8c35c410d800203640138c6d021a342c7f582dd05b6343465c8ac300510436000852701c626545014107805a000406c8b1f006e01e42eb8027010200ac68682dd1c262b2c2b482151bc609946ef4103805a000403c40d98002036401683070206036401680011a0a041c47e8d00820f00b4000828b0392201401582cd18da342c68682ad05c20b74326830b05e228b2081c0d9005a000403c810188fa02aa07ec40d098e04da06cc5b30002036402787e1081a267c1e28c411b2e1ba41db40d981b203f400085f7133d03f62d989310b2232da06cc5b30002343c48c82a9078902ee19b82a7052102ae2c880b701b20194055802d106a07ac2718620815702dc05580011a0502ae05b80bb00ca03642c88001004e343426382dd116a247468785ed06aa0e1c0804065816e000405d85910156340c686800119fe0194687850f01c2040a032c4c7000233fc0138355020614340a88bb101fa1c2c8468065126e205a081c4c70002009c24287bd1bd620dc080c151176102ae05b80bb015616440168101144e09d46b38d73115a35c2080c101101203840168459098e07ac45883b10092119c6fb863b0901) (ReplayFast.packedGroup 6 0xc818418980060b5a0c3c0030d89061600186ce8307000c79d4181800619aa0bfc0031fd505de001879482e7000c2044169800613fa0afc00315dd05760018aca82b7000c70c415980060fd20a9c0030799053600182748293000c1214145800610520a1c003081d050600185e2827f000c47a413780062782095c00304d904867f3870d01c9044600188e08203000c13d40b785ee02da010c475004215da06fc003076a134a06ec0030b35030600186cc817b000c2b4408b80060fea03dc0031199016e001827080970c0c06e82f91e2e02f41504019801a012400c808b009607f4240803b0456016c0448419056e01ea044c0030ac5016e4008c4a8097022c76a84808033030461e859301160044100876d15623a4400c89d714023b542ca8223020217040448111066601a40f08395009630ec6208c37187e413461a404b88c2037c025817b0256059c2868487060a1a0c61d800304ea30fc02d831708f23152060c08b0c120304036812104021db47488ed5006904860908b928263005c0958127031a02540b480808243000c1f5808b0b2a246c76a81e30261030604580c102420032060c593011604dc100876d15623a4476a822306361f8c080813f01160bcc3bf80c0827f182416541378b26000c1208799026e04fc7148b990afe314a09fcb971202312a09bc00318ae2e6c626849d117104c60018785187d048601d8480823f07fc2e282270d4904761f585a48237000c3eb411980060852087c595021e30dc1f0800309ba1f1a088c08b0d22044400c801104021db418d83a512ba040451b410f986e30fc619810f0116046461e81130696049208cc003098e22241e883df000609043268275042a1e9430586eb07ae2a642ec85a0821f315c62d810f189a04560018808821f000c3b5410b9c360416001825081fb000c3ed40e780061c02072c0030481021e04380e500da2e542f08c4281cb01b46188087011630a4013806d0ada1cfc07380e51729039e013856d0e7e022c61480e71fe22e42073c06d01cb07a40dc87f11829021e0438c3d01c617540734087810e310407280e7986a2e4c2f08c3281cb000c12886e30e0a1bb40008c29172602944fc8c1f18260ab427c8790814b000c48d406d800602946148001004e039c609806d187902962ca808b08ea0af418180e505f20bcc2e288d301820292072c08b08ea27cc18180bd014b000c04580a508ea03942bb8e7709260a8c0738c3d04a2000c371870510562e7460d85a91fce13041c28c24814b03f4614808b0606039c61e81051e2a27cc05e80a507c2000c07287290f8e128c5c840a581fa30a408289f301160c0c78a80bd172e16540524105800603f461480e7187a0b4c17c82fb020a308432b8c4e820b000c07e8c2901ce0bec10a8deb04a2381461e83e10f7e041476f8c1a820b03f461482f91821039e08780e6819f0394067808a81cf039c61480fd8002009c02e8c3281cf206c04540d9899e0b7c27d40cf940a0b0473f82fb05e604641b38890819b0be450240c585be1c4a060c303040200440448ab0816f03840c440a5989e000c1f585a90c1a13040828c208147000c08a4087810e30ec61a814909822902043c593010d02760018510810f000c269800f202230aa032c0030a79003e000802d004d00362698003800623f4006859300ca003400185b1001e050481c89650b2a368c2678159205e20146d08c91109a08ec81b4065800624c42c9800d8006021c0078141001a14d408f8d311982164469e84cf00ca34d44028d3b18ea21341ac87d91a5d01960438003001e330408f859102b234f2018c3030062233a001c003010e019404e40039916000c0528593001e0034750823b01ae03141698d8308160fac27d4081838a071c11485c480070314052866d001a0fac060865d00063b7c3d1860b0e2a133c05181411ace20fc16f82930546042c31c83510d16154c240808106f5000e00680b700061c9450e83e3018a0d9426783f2818b003c66840a381fe0292001c0b7018a028c00683eb001e03340018ce6819b150c1b284cf0b223732001c00f028233a41ae800319da1e6c47b40a3801e00340518d8307c6150c66840c5816e0294520859314ce130443480a2816f02940078141001a006c05b80c11482164c2ca851f14ce07cc21684f70356139407f86950ae615841c5817b07f2059c1e785cb10a5030603280a4816f360c05b849307a20f7c0528595001e102c1b240b7814a1654007840b0c4502966998087810e029401683c4814b030c043c001010e276c052858d1a3d02960438001133e041c67f89550155021e043800f014a00b40558cea814b021c016901d110e0032043c02d001a029404380e5143a01741d885910e4a13042718ef12092124c2008732814b00340f4802d001e2a2416d85ae810f00b4143800d005a003c2c880870b6633948468dba810f003c0068ce1211a36d2033c493003a288a032c5931439016604a814480831a54165402586c234d2007c00f004a03fc02c80650082027450e8725015600340f480d900ce124c59a897709c5019e00683e303d203647d08b0a80830034007802500b203fc0838d311a661e3461480671a6a01045334067820e039c0a04065933e340c08385b119ee164c6844059801e04fc012800f00b2041c03280ff023d)) (q (ReplayFast.packedGroup 6 0x3fec4b14005816e02e40a381c3038a0a8c018834b000a001c2ca80bf03c20e4c1c889eb0d02187428683d307a22b341ef883f1bae373425c8c58817f16541518031046e093c108861d07a20f7c41f8dd71ba606d462c40bb80620b7c20840b9816e001405c8595006203840728101020a1c5c3ab86e101760e8416581c50eda078c05f82df099e1fe48118be4817f2f9c41d811c8177039438686f30062234c1df822104020a8c3c8815d05be2f9a05cc03107460efc151859502ba0b7c6ca40b79802360c6c8804d0b1102c606c8410815f05c408240a1959e0412042c0851f19024e2f981eb1372168c2798650810b02140d980391a690216154803105b6057201ec0011a06043467f403181b600f40188cce807b018405480e319d100c607180e1006200046668cd1160e00dc66981071972317c66e803d0156335a018ccd319a200c46608cdb0b26140466b403d855204040ae8197007a16643ab82d505b2079421f84450936125c05d858680ef1fc469d406787660eac1198eb080bf0004660405185520572018c5951981007e4ed80ab1a110076018801d003d00c60168031020e00ae0008cfe803b001407f802b00be07cc00e805080bf017c07f802b000a003419e852907c206fa020c1fd0b7500ae018822b1daa1a2c0158eb103fa086c02082cb074202e408f40419daa07f41158040803f34cc00f806180ee003200fc0051a61007607f8691003a07cc111822b000a018482587fd044e086c00f867d0a2e1aac35787230b0212da02fc0050b26165439a405180be0072020c691028e19d433e86af16d100ae01880ff19861a2c2e98eb10081001600280ff005605ac00280ff00ce15c4018800501fe164403c802d1a6600ac0288151010a024c6a14085800a03fc015859100f200b469d815b066a021421880de80a301e40168d3b020a386c050805112f6056c19a8c75020a1b8c0b484a11ef5014610688e3176d00ae018800501fe1fc4533851f1482124c2608067158601442c88641005601e4340867b1a760cd43418709041a2edc159850880cf003c02ac0fd1a65014653384a7085a290407180550f1a01442728165068a15cc0bd86ff16510016057806714ce129c520851f01c61fc401885930b2a05841c581ab0d2a1fbc35488530696088c2e58081034a171412d83cf06460c6c0f083f9000a005c2b9819880cf019c057c001043d02861038d5680ff03bc5df40678b26019a037c0db0261019e0378a13021e0754033834b024a053471b866d1b12360c74a8c8a80df00c42ca8067069604941d283a307420e2c06d82cb00de02143b681c50d5210642138ec1027a075c286851d02ae113c058848100fe053c05f407f816212040a9406787161654018811301020a8c51e87e307563ac40378067066a01fc0a680e51c220a440cd8bfa80ff053470882911acd019e04286a90b963cca018c0e100ce032c2c98e75047600c401c4067815e1e7c7508323069a01fc081896b0cfa0e4c03380a106d206bc14082d12096018400e40a18ba6173c2398e1480cf3a841a6879f064601fc4b5867d072602bc01c8067015603a2033c79f1d420c8c116807f00ce1a9c493865305a1019e1a680fb0f3e3a8419180af00fe00e40708079005a019c05081a5080e37e410140a186460eb41688691044901fe05080e114421f2c00080af0f3e3a8419182a302ce02dc06b81a5044e34cc0818d3b00ce0ed4286807f044e000450685cf08321a0c0a28177032635220b3c0af0f9612ec0708a210f3e3a84191834d02da059c2c98e750d1e27ac32a80d1044e171422b86930fde048c15a86a90a1614740d381dd0bfe0c7414441678f960004057879f05460d3475081031a6634ec03381750a1a02ac61482250d0606440c987e502cd064e3d487af0dc638dc5b18a3118f106466a48bf90c8e355a0b6c0af0f9600043e68913020634cc69d83b518521434055844702cf31fc0b48d5681431f2c00080af02ce05b43e680a082db3b5405780e114423a842748e7502d702ac2cb416781c20004057834d01f6064406b80670405040e057879f1d420c8c1a680e1188e1a0433f853109761a4c34a82d101a2040c0bd80531daa05b437c8567141a0ebc0b380fb0c7a191409182b50a15059e055839682070d34070816b02ce01542b3837f015603ec35a40af869a0384388851f015e19fa065c0e10206255451080b30195040e3cf8ea1069a02ac11285970156040c1a68ea10c861a042868d330d221a543cf832305a202cc04289a50325089607486430cf9021604283d30a66275210fc0b301bd01465338a4100a2129c272421593f63e0c4e14213945e359a106c0ff18ed082e17181a28187030c63542099bd60462103c9011775052e0a58d3a840734c45da8cc105ca34d20a1c143205a34c20c9c41902a50146071851b03263a6a001c00300a107ee001831483ef000c18040938006024a03bc00300ed07c600189c0815b000c05641ef800623720f6c0030b51045e001811683bf000c3e941d5800623c20e9c0030919074600188b8839b000c30641cb8006145201ec0030079071e00187288383000c45041bf80061f1a0dec003114506c60018670835b000c20941a9800621ca0d1c0031139067e001887681df000c077419d800618d20cbc0030c41063e00186768317) (q (ReplayFast.packedGroup 6 0x2c0328d648027004c005801b00ca03943d281010dbe35d40e08ab3022e0b4c11b8813186500be060803703d607040458101020a0b642ab873f0dc20f840c1809d1ef206dc2d384eb04c600ca009c1b301fe002c69880351a66049c04d400b8026002c0178d3303aa0424614402f8016017c6b381d5020230c405a82131c55002e017803b0026002c1e08055010e01ec645803d83522f1a017c01300161fc4017403b8026002c3f880c1005f34bc00acc87178635bc0f480ae80270094005c03d002616540054013803a00f407f8b3f0fe2004c017400b807a002c01d8085002a075400c400b803a00f407f87f10b26002c17782ff00d211ec0208b691131002e01e80ff001600742c98b3f000a01bc622813a801700743f8803d01fe2cfc00d80170026164c00580b700de016405c818d010228f412d81e103fe1f8a02cc4fd00b102de16982ff016e020201ec03d043e053a053ccf71a1a152c5d8403b807604ba01ac1031769004e1008ed5017e1db474880350402004c0e1882f038a01a40f08031014e048a005c01b00260a2c3f8800b018a070c0e2882f00d23b5c0f080a71c19031600d820103fa07fc009846f1ce207643f181951c19030600d80131d1d026e69981f117e90216073800a8053006c00980910052021405d859d17a102163f88085134e1152042c1e90dd2162c0424087972630cc0f487f1187a01c60578c1280bf006c0738928807f35ec5e289cb1af1006e01d8595003500ee00d80ff00e2043c02f809b007e00ec34580190546232441f83e106ed00fe00d80ff00e200fc0878087003603fc038803f0136017c26784cd021e03043f88209063d030616f898702b9026e00d8071021e30fc0068095809e362a038c00d0092006c2408015001500be3f88595005e11ba01fc201002202fc558806b007e025406240318492093c0d2402f8402004405f876d147a0c243838f93013641aa00dc02f0062006c5da80b51852017608b8d328063037c017c01b00be0a2c000803d020e0544017805d051600f416d8051006101765e9813d016a3102018c11d174e02d4609402f80be00bc0008151051600c401e402f85b60a2c060803c8037017c02e807100c21fc400d80dd05b604340f48a89039e1d243d28799097e13040178957191103763f88d311a720f8c3788441134a3d543ce8c750dda3814726878103c634dc76a8a7b00f101c602f8071000234ec0818d3118ea0ab42378493024101c6145814f00e234ec7ac8c7480e30b6c038405d80be002469982db00ba0374690817f18dd037614581110c663e02038c28b034600f202ec05f05b61fc402e807903d2073c36f80711ae9017e668805f01ba02fc02480f904d2017a06ec153175e0f8c09f800d07fe046a02fc05f01b9054e06e8ccf000233040ea80e5183e043c49b40e3892603ba06ec28b01fe33040a781f100f6307c07181a918bd021e61a80871871018e26f87f100c6054c6ba406380c2164c0ab815300c6056c5ac848101b9054e0a9815b8f1a01820abc5931a6633dc06cc103022e03645da806d016a2fd20a9c11700d901862c980eb00ba01843f88d011a62333c2c88d7f05c60702018c7f102a6055c0188bfa82af055c0188bf482af00c45f68f9f17dd054e698833d01b903ae00087f10b260194698405d81d61fc40a88d670b2601720a8cd0319a203fc6638d3281d70004075414f807a33da031cd331a06018c5e3414781ba34da02ecd331a0601746ba41458092037209ec02d022e363209dc4c104120f72019c2dd006504c61798e9e825f33845ea805b1b69049e05a80fc824b07546144005800a284a091c00502c5033600280cc80cb00140324021800a0082001c0050005047e00281fa81db0014076411d800a0ba2038c00500e1045e00281d2822700140e5410f800a23a2084c00502a1040e00281c681f700146fb40f9800a2362074c0050275038e002820e81c3001430840db800a06c206cc0050359032e002819e818b00142ee40bf800a1ada05cc00510fd02d60028df8815300140934091800a37d2005c005001500c600281168047003c3694009800234ca003c01d0a250016002800700110016062800508fa00e406580a90062008c3b682010b26165415180b91b8624246df4023800a00c407287a51e9a0fac12580048013001405f83610009001e06280cb00620b6c06c8ddf039e03940f182370062001426480cb05b602a400380090f4a1c5c1ed8f530c9e04241ef843d02fa02440968023016a01145cb40d99bc60462065c005015203846b280c5800a02fe095803081772f3c3f88bc4817300c400384cf107e3e7406240b785460572042c7f1192501de03b8d30800b038c0024025836603fa002c0e11ad23234018802505b601440028d04804b00140ed80b7010a31f2002c0b7000231f40708d43000a009205bc0b7007207240708d69000a323205bc595007200c407080b70eda0a8c6bb8d95040a35a205bcd950062133c04e81ed17b5001669a85951a6a00c4002876d05463654267883f018a0f7c0968ab8800b02ac69a800501720b4c018846d099e02dc1ac8030817300c407c8457000a02ec1fb80b8817700c407c8457038a048c05cc46d05be133c4b1812f016f2f8c5f4888f17bd001601880f90176001410083f70b2a42140ec8d95099e) (ReplayFast.packedGroup 6 0x2d4801800c80270b4c15181291ad100261e08009093e060a004cc8b00123222008c1a901963592007c0131a6600440078d371a62007400a8c74802734cc008800f001a269469b8699003a124c0094015893e004e2cc8d3e8023000c69a400f800634d40078d391a661104008818f19810046699800f1a72039403d87b1006628cc0998bf4801f000c055400b915634ca004c0090002001c636802d0196325c0a48ba70a1e392c0c58bed016a07bc60940099912000c0038c75007200246498a090016325c28789ad1c8a2fb4647822b156207445d3400b8012324c06b879f192a0a8c07740098006137c01c4007991a000e00680110006003c004804f000e002c5ac802304c2000a005c003009e003c005859119a204e404a4007800e1202008c05f0012003c0058011174e20d447740118006003c00481e9001a020c07240038012003c0d98007000601b4618801b00220cbc5ac8c1303522e4a008c0090022003c00381010e7e01b4618801b13322e4c5ac8beb002606ec61987f11f1d004600380031872000c03d8d84801f009403280071a6204946994009800e009c0128007000230a40018d37001631d469980eb1a7600240ea8d308013229470389fc800f001c0008009001e2fc40fb8d02801f003c00380010012002c01083c1021200a400a802b002201342c8878d007500ae0658b8c8023001c084800f002200ac10c8607179d00ae0088219000e0084084800f078200a400a88c3006900860078007005a0044004802100562ff46be8d810ade35d2015c0110012004c0708bfe8043003c0088009067a004c5ff8c070836077c5f6400f8fe200840608009001d0086031800a802300240018c03004a36140268146800f00240128003000e33dc37d80110fe2008469d400781822b0c012800708ea34ba003c0090006004403380250fe200ac00380d28057004423780110fe200942498031004a34fc151814a80230024012801080130024012802b007e34ba015c02f0c1200aa01fc133003500ae00480b511f2006c015402f801204cc005801b00c235ba004c8f90016018c01780b5004a002401f80011a7611bc23a8493054631d402080ef19910106000802501ca1c347f3807e807f00fc05a802f004a34f45da805b198100fe05a802f004a047c68680c319722ec435e80e48077362c6818bc704163342004c02f016a002401d8041007e008c68140419a0235fc667820b178900fe0058063000603940818799174e2f2c4fe8bce807700240128d3319ee03646984009804a00040058063016a002401783790a1a00ec69e84cf198100ee012800301ca1ec40a1800d07fe2ed43ac8d3080570054015403581962e9a017c591001500962c9800a8047032c5e3402182161b1c63a4011800634dc698801317e9003e0018d6b1aca004c5fd400b801601e400080030022003c2ca8d36801f003c00580790022000401081d50b2a34ca010c00b00f2003c008800100ca165403b8c29018234bc01080071a7d0046001800f01ca1ec40058079000200440118da3187e34f46ce810f181228cc6c54023801601e40078003002200040118d37000a30e2011c00b00f2003c008800100ca008c69c80051875008e0a4872d020a1b8407287a50fe217cc011802f0b42009432684411b1100be2f983df07d60f3c20c8373042e070c55881e314ca02ea012c0f307ad008e2f981050dc2000403b8c290c9a16841f581f88023000400180231a6e34e40088d3c804707546c580e50f4a1fc400180231b32112434d818707b233545e583df002e012c10080450eda3a4476b402383aa361c008c1490e5a041437084490ffe01cc2f9814107be18ac1e785a30832078c42b8372801f002c03c800100ca000c6bc8d7b1a6217cc0078c33089216546bf803f02921ffc0398011040202fc39683df0c0601140e1814100860ccc315806b04fe035453f400f9af603940008d31021e2ff40018d790f6228cc6ba400b80ca00940058077001e00bc08f8d64801f07ac00187f11b42366c2f98189187a030408f8d6e801700ec01a800b1a6230a469980970b11002e0f58041001e3104011800b08923b72020c98100e100ee69c81eb015e324201ac003006a00ec0208d37011a34ca020c1eb000602bc0828851191d00ee5fa81eb015e2fb201ac133016a006c08286091c36000c04c81eb038206e416980f1002900ce0238c288063000c69b401388420222005c001137a000e00183e10226000e009800b000634c42ca8d7f003a36040198d7b0d4600d440d80cf1042052408288291c36036c15182bf057606e401881e3120641ac0d08cce806b1a8c6be819d0c9a0b4c1f68f1509820a8c0718ef08067004c00180c8802700cc01a8593002601e201ac03300161fc40018d3b18ea33dc0598475076a11bc1518493006a2ed42af8cc10e8e03bc69e40358016000c0198cf708de129c255849308ea0af415180ed0fe234ec06886f5034e03bc03a8d3c8067009401987f1000634ec63a8bb503ea02ba019cac30006002c023805d00d9000e00581051c36000c0008119039201e401385910212029a009c00b00260d1c0984013801605e418182270b8a070a005c0650026002c0198019022e35d2019c0c10065004e0198013029e006c0008009006a23e406f4035800203f2009c0130067)))) (q (q (ReplayFast.packedGroup 4 0x5400d802119ba06f42648dab11020552010c003036600e4007802d006e004400480150036065c6b980e5001a012404180c717a5006e0018197036600e400781490232022c05e800d014220a46f5837d0472023c15882af031e297c17387730ee21cbc2c1833b0301005600181b3007207ac0074009800606cc01c800f03d6004408280af0142386c37082b1055e06dc00181b30072003c0458263017a0df4072800900ae00dc7d9857d0d86208c3a98755043a091431780928023000c0d98039001e015c0168037192e2bd40088c13026603a41358c5e8023183c64540098042004400a800902021c3c010801b093e057c0ac84190982008c2708d6700a20aa416980a301ea03dc10b812d02de01f40544023800606cc01c800f029a38dc4ff849f02be148c09b845f02b2151c27681010e1e00dc5838ccd0dba065c154871f0352079c09a80f48013005400480110043006c00a8c5f000606cc01c800f005a325c0a68e3701ca322c3f48a8d1826130405a8ba703460b4c25a401b8036322c0b980148037006c008c003036600e4007800d002235d440080b51789006e7a880158006360c00d801517910076646801d023e35a200ec003036600e47cf800e8037000c080873f036600e400781e90346027c16982a3025224946b440158006) (ReplayFast.packedGroup 3 0x1c68080011a62012405f8005178a0fac00280071a0200046988185145100160048001000a01540078595022a362a007c07b0292003c00c8e4b187227e45f58a330ef5003e03d812b183d00160018009000202ac0028d391a6604244808bb48013000c00f8007800606cc01c800f0022001c0a280fa800f003400181b30072001c0048213001e291401e8003036600e400380090426003c5228011009a08544a74011800e0292004c003036600e408f800e800f000c0d98039001e002400380530022334c4948bc903d2068c0d48013014100460018009036600e400e800e8013000c0d98039001e00b401b80110012)) (q (ReplayFast.packedGroup 2 0x3002007c003000e34140008d35000a2f240078d6919a60f8c0588c8c801f000c0038d05000234d4002800f19a6033464680ad1b25003e001800507c2001c68280011a6a16540e68d94800b000c002800f1802039400180050336360a007c003000a001c68280011a6a35dc0878c3703aa360a002c00d000a) (q (ReplayFast.packedGroup 1 0x6147fb400b87c20012003c0050006002c63a40038006001c68280011a6a003407380be801b003400180071a0a000469a800f002e360c02690030122) (ReplayFast.packedGroup 0 0x90002001c0058005037e002c0018005093e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31355 : (runProg 6 (evenMask 217) (s31355,get4 s31355 0) p31355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h52 h57 h66 h74 h77 h85 h101 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u52 Z2628 52)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s31355 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1018,Z5524,Z1018,Z1018⟩,⟨Z1879,(R (R Z6975 u21 21) u85 85),Z1879,Z1879⟩,(R Z2887 u116 116)⟩,⟨⟨Z300,Z4257,Z300,Z300⟩,⟨(R u96 Z1242 96),Z5834,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7224 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z531,Z4779,Z531,Z531⟩,⟨Z1405,Z6244,Z1405,Z1405⟩,⟨(R u112 Z2280 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3394⟩,⟨⟨(R Z745 u13 13),Z5080,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1580 32),(R Z6618 u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2481 112),(R (R Z7651 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3613⟩⟩,⟨⟨⟨Z160,Z3863,Z160,Z160⟩,⟨Z1133,Z5573,Z1133,Z1133⟩,⟨Z1943,Z7058,Z1943,Z1943⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z333,Z4485,Z333,Z333⟩,⟨(R (R Z1306 u81 81) u121 121),Z5980,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2146,(R (R Z7265 u74 74) u101 101),Z2146,Z2146⟩,Z3211⟩,⟨⟨Z559,Z4860,Z559,Z559⟩,⟨(R u32 Z1432 32),(R (R Z6356 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2342 u101 101),(R Z7543 u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3436⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5225,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),(R Z6748 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R (R Z7682 u21 21) u85 85),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,Z3645⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3981,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1168,Z5679,Z1168,Z1168⟩,⟨(R u35 Z1989 35),(R (R Z7117 u21 21) u85 85),(R u35 Z1989 35),(R u35 Z1989 35)⟩,(R u115 Z3042 115)⟩,⟨⟨Z366,Z4677,Z366,Z366⟩,⟨Z1342,(R (R Z6054 u21 21) u85 85),Z1342,Z1342⟩,⟨Z2189,(R (R Z7320 u21 21) u85 85),Z2189,Z2189⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z614 u74 74),Z4913,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u77 Z1498 77),(R (R Z6453 u21 21) u85 85),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2388 112),Z7578,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3498⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5333,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1712,Z6817,Z1712,Z1712⟩,⟨(R Z2756 u50 50),Z7752,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3703⟩⟩,⟨⟨⟨Z267,Z4093,Z267,Z267⟩,⟨Z1201,Z5765,Z1201,Z1201⟩,⟨(R u48 Z2044 48),(R Z7178 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3108⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4749,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1377,(R (R Z6124 u21 21) u85 85),Z1377,Z1377⟩,⟨Z2238,(R Z7345 u101 101),Z2238,Z2238⟩,Z3331⟩,⟨⟨(R u77 Z664 77),Z4983,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1535 32),(R (R Z6482 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2434 112),Z7631,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3542⟩,⟨⟨(R Z983 u81 81),Z5393,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u52 (R u35 Z1821 35) 52),(R Z6861 u101 101),(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,Z2807,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z5543,Z1029,Z1029⟩,⟨Z1886,(R (R Z6980 u21 21) u85 85),Z1886,Z1886⟩,Z2946⟩,⟨⟨Z310,Z4289,Z310,Z310⟩,⟨Z1250,Z5849,Z1250,Z1250⟩,⟨Z2113,(R (R (R Z7228 u21 21) u74 74) u85 85),Z2113,Z2113⟩,Z3179⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4794,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1409,(R (R Z6248 u21 21) u85 85),Z1409,Z1409⟩,⟨(R u112 Z2287 112),(R (R Z7508 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3415⟩,⟨⟨Z749,Z5094,Z749,Z749⟩,⟨(R u96 Z1600 96),Z6646,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7664 u21 21) u85 85) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3869,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1139,Z5583,Z1139,Z1139⟩,⟨Z1963,(R (R Z7095 u21 21) u85 85),Z1963,Z1963⟩,Z2999⟩,⟨⟨Z342,Z4509,Z342,Z342⟩,⟨Z1315,Z5988,Z1315,Z1315⟩,⟨Z2165,(R (R Z7270 u74 74) u101 101),Z2165,Z2165⟩,Z3249⟩,⟨⟨Z563,Z4875,Z563,Z563⟩,⟨(R u96 Z1446 96),(R (R Z6404 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2359 48),Z7551,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3452⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5252,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),(R (R Z6756 u74 74) u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2682 49),(R (R Z7686 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3661⟩⟩,⟨⟨⟨Z194,Z4017,Z194,Z194⟩,⟨Z1180,Z5694,Z1180,Z1180⟩,⟨(R u35 Z1996 35),Z7125,(R u35 Z1996 35),(R u35 Z1996 35)⟩,(R Z3048 u121 121)⟩,⟨⟨Z380,Z4717,Z380,Z380⟩,⟨Z1355,Z6064,Z1355,Z1355⟩,⟨(R u35 Z2204 35),Z7330,(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3317⟩,⟨⟨(R u77 Z647 77),Z4919,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1505,(R (R (R Z6462 u21 21) u85 85) u101 101),Z1505,Z1505⟩,⟨(R u48 Z2403 48),Z7590,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3505⟩,⟨⟨Z936,Z5353,Z936,Z936⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6822 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2776,Z7768,Z2776,Z2776⟩,Z3710⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4113,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R u32 Z1212 32),Z5785,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),(R Z7186 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3119⟩,⟨⟨Z472,Z4758,Z472,Z472⟩,⟨Z1388,Z6158,Z1388,Z1388⟩,⟨Z2242,(R Z7370 u101 101),Z2242,Z2242⟩,Z3339⟩,⟨⟨(R u77 Z668 77),Z5017,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u96 Z1556 96),(R (R Z6488 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2456 48),(R (R Z7636 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3560⟩,⟨⟨Z992,Z5404,Z992,Z992⟩,⟨(R u35 Z1827 35),Z6868,(R u35 Z1827 35),(R u35 Z1827 35)⟩,(R u115 Z2818 115),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3852,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1039 u116 116),Z5551,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1893 u33 33),(R Z7037 u74 74),(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2965⟩,⟨⟨Z320,Z4381,Z320,Z320⟩,⟨(R (R Z1279 u9 9) u57 57),Z5865,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R Z7234 u21 21) u74 74) u85 85),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3189⟩,⟨⟨Z542,Z4807,Z542,Z542⟩,⟨Z1413,Z6276,Z1413,Z1413⟩,⟨(R Z2319 u13 13),Z7512,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3422⟩,⟨⟨(R u77 Z764 77),Z5153,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1604 96),(R Z6731 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7669 u21 21) u85 85),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3632⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,⟨(R Z1143 u85 85),Z5624,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1969,(R (R Z7107 u21 21) u85 85),Z1969,Z1969⟩,Z3018⟩,⟨⟨Z350,Z4585,Z350,Z350⟩,⟨Z1324,Z6004,Z1324,Z1324⟩,⟨Z2176,(R Z7277 u74 74),Z2176,Z2176⟩,Z3260⟩,⟨⟨Z579,Z4883,Z579,Z579⟩,⟨(R u96 Z1456 96),Z6424,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2364 48),(R (R Z7568 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5286,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1651 96),(R (R Z6794 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2693 49),(R Z7708 u101 101),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4053,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z5704,Z1193,Z1193⟩,⟨(R (R Z2025 u99 99) u101 101),Z7136,(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩,Z3075⟩,⟨⟨Z391,Z4734,Z391,Z391⟩,⟨(R Z1359 u74 74),Z6094,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2212,(R (R (R Z7335 u21 21) u85 85) u101 101),Z2212,Z2212⟩,Z3321⟩,⟨⟨(R u77 Z652 77),Z4923,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1520 32),(R (R Z6466 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2410 48),(R Z7609 u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3527⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5362,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6827 u21 21) u85 85),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7815 u101 101),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3741⟩⟩,⟨⟨⟨Z288,Z4197,Z288,Z288⟩,⟨(R u32 Z1219 32),Z5810,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),(R Z7208 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3127 u57 57)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4764,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1396,(R (R (R Z6185 u21 21) u74 74) u85 85),Z1396,Z1396⟩,⟨(R u48 Z2254 48),(R Z7376 u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3355⟩,⟨⟨(R Z694 u13 13),Z5043,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1560 96),(R (R Z6492 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2473 112),(R (R Z7641 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3572⟩,⟨⟨Z1001,Z5413,Z1001,Z1001⟩,⟨Z1859,(R (R Z6947 u21 21) u85 85),Z1859,Z1859⟩,Z2840,Z3799⟩⟩⟩,⟨⟨⟨⟨(R Z139 u99 99),Z3857,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1114,Z5562,Z1114,Z1114⟩,⟨Z1924,(R Z7050 u74 74),Z1924,Z1924⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨(R Z326 u3 3),Z4409,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1286,Z5934,Z1286,Z1286⟩,⟨Z2141,(R Z7241 u74 74),Z2141,Z2141⟩,Z3206⟩,⟨⟨Z550,Z4820,Z550,Z550⟩,⟨(R u32 Z1424 32),Z6292,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2333,Z7528,Z2333,Z2333⟩,Z3430⟩,⟨⟨Z775,Z5177,Z775,Z775⟩,⟨(R u96 Z1608 96),Z6741,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u52 Z2645 52),(R (R Z7678 u21 21) u85 85),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3639⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,⟨Z1154,Z5666,Z1154,Z1154⟩,⟨(R Z1974 u101 101),(R (R Z7113 u21 21) u85 85),(R Z1974 u101 101),(R Z1974 u101 101)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z354,Z4645,Z354,Z354⟩,⟨Z1335,Z6024,Z1335,Z1335⟩,⟨(R Z2185 u74 74),(R (R Z7308 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z599,Z4904,Z599,Z599⟩,⟨Z1479,(R (R Z6449 u21 21) u85 85),Z1479,Z1479⟩,⟨(R u112 Z2378 112),(R (R Z7574 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3489⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5309,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),Z6808,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2748,Z7729,Z2748,Z2748⟩,Z3679⟩⟩,⟨⟨⟨Z257,Z4073,Z257,Z257⟩,⟨(R Z1197 u85 85),Z5724,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2029 u99 99) u101 101),Z7156,(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩,(R Z3103 u116 116)⟩,⟨⟨Z405,Z4741,Z405,Z405⟩,⟨Z1371,Z6120,Z1371,Z1371⟩,⟨Z2228,(R (R Z7340 u21 21) u85 85),Z2228,Z2228⟩,Z3325⟩,⟨⟨(R u77 Z658 77),Z4948,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u32 Z1530 32),(R (R Z6476 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2430 112),Z7615,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3534⟩,⟨⟨(R u115 Z971 115),Z5378,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R Z6840 u101 101),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨Z2795,Z7849,Z2795,Z2795⟩,Z3760⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4229,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1235 96),Z5824,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R Z7217 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3147⟩,⟨⟨Z512,Z4774,Z512,Z512⟩,⟨Z1400,(R Z6190 u74 74),Z1400,Z1400⟩,⟨(R u112 Z2273 112),Z7491,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3380⟩,⟨⟨(R u77 Z706 77),Z5063,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1574 32),Z6528,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2477 112),(R (R Z7647 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3591⟩,⟨⟨(R u52 Z1009 52),Z5473,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z1869 u99 99) u116 116),Z6964,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,Z2869,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3829,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1021,Z5526,Z1021,Z1021⟩,⟨Z1880,(R (R Z6977 u21 21) u85 85),Z1880,Z1880⟩,(R Z2888 u116 116)⟩,⟨⟨Z304,Z4273,Z304,Z304⟩,⟨(R u96 Z1244 96),Z5836,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7225 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3158⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4784,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1406,(R (R Z6245 u21 21) u85 85),Z1406,Z1406⟩,⟨(R u112 Z2281 112),(R (R (R Z7504 u21 21) u85 85) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3395⟩,⟨⟨(R Z746 u13 13),Z5081,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1581 32),(R Z6622 u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7660 u21 21) u85 85) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3614⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨Z1134,Z5574,Z1134,Z1134⟩,⟨Z1948,Z7064,Z1948,Z1948⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z334,Z4489,Z334,Z334⟩,⟨Z1307,(R (R Z5981 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2156,(R (R Z7267 u74 74) u101 101),Z2156,Z2156⟩,Z3222⟩,⟨⟨Z560,Z4861,Z560,Z560⟩,⟨(R u96 Z1440 96),(R (R Z6401 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),(R Z7544 u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5227,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),(R Z6750 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R (R Z7683 u21 21) u85 85),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,Z3647⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3985,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1169 u21 21),Z5681,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u35 Z1990 35),Z7118,(R u35 Z1990 35),(R u35 Z1990 35)⟩,(R u115 Z3043 115)⟩,⟨⟨Z375,Z4681,Z375,Z375⟩,⟨Z1348,(R (R Z6056 u21 21) u85 85),Z1348,Z1348⟩,⟨(R u35 Z2191 35),Z7321,(R u35 Z2191 35),(R u35 Z2191 35)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z616,Z4915,Z616,Z616⟩,⟨Z1499,(R (R Z6454 u21 21) u85 85),Z1499,Z1499⟩,⟨(R u112 Z2389 112),Z7581,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3500⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5334,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1723,(R (R Z6818 u21 21) u85 85),Z1723,Z1723⟩,⟨(R Z2757 u50 50),Z7764,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3704⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4097,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1203 32),Z5767,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),(R (R Z7180 u74 74) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3109⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4751,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1380,Z6130,Z1380,Z1380⟩,⟨(R Z2239 u99 99),Z7346,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3333⟩,⟨⟨(R u77 Z665 77),Z4996,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u96 Z1546 96),(R (R Z6484 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2435 112),Z7632,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3553⟩,⟨⟨Z989,Z5394,Z989,Z989⟩,⟨(R u35 Z1822 35),Z6865,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R Z2808 u51 51),Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3847,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1036,Z5545,Z1036,Z1036⟩,⟨Z1887,(R (R Z6981 u21 21) u85 85),Z1887,Z1887⟩,Z2958⟩,⟨⟨Z314,Z4297,Z314,Z314⟩,⟨Z1254,Z5857,Z1254,Z1254⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R (R Z7230 u21 21) u74 74) u85 85) u101 101),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3181⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4797,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1410,Z6252,Z1410,Z1410⟩,⟨Z2292,(R (R Z7509 u21 21) u85 85),Z2292,Z2292⟩,Z3417⟩,⟨⟨(R u77 Z761 77),Z5107,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1601 96),Z6696,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7665 u21 21) u85 85) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3870,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1140,Z5585,Z1140,Z1140⟩,⟨Z1966,(R Z7099 u101 101),Z1966,Z1966⟩,Z3005⟩,⟨⟨Z347,Z4557,Z347,Z347⟩,⟨Z1316,Z5990,Z1316,Z1316⟩,⟨Z2167,(R Z7274 u74 74),Z2167,Z2167⟩,Z3250⟩,⟨⟨Z564,Z4876,Z564,Z564⟩,⟨(R u96 Z1450 96),Z6408,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),Z7565,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3454⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5269,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),(R Z6761 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2686 49),(R (R Z7687 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4033,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,Z5695,Z1181,Z1181⟩,⟨Z2013,(R Z7129 u101 101),Z2013,Z2013⟩,Z3052⟩,⟨⟨Z382,Z4721,Z382,Z382⟩,⟨(R Z1356 u74 74),Z6076,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2205,Z7331,Z2205,Z2205⟩,Z3318⟩,⟨⟨(R u77 Z648 77),Z4920,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u77 Z1508 77),(R (R (R Z6463 u21 21) u85 85) u101 101),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2405 48),Z7594,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3506⟩,⟨⟨Z941,Z5357,Z941,Z941⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6824 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2780,(R Z7800 u101 101),Z2780,Z2780⟩,Z3719⟩⟩,⟨⟨⟨Z276,Z4117,Z276,Z276⟩,⟨(R u32 Z1215 32),Z5792,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R Z7202 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3120⟩,⟨⟨Z475,Z4760,Z475,Z475⟩,⟨Z1389,Z6162,Z1389,Z1389⟩,⟨(R u48 Z2243 48),(R Z7373 u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3341⟩,⟨⟨(R u77 Z669 77),Z5028,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u96 Z1557 96),(R (R Z6489 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2457 48),(R (R Z7638 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3561⟩,⟨⟨(R u52 Z993 52),Z5405,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 (R u35 Z1828 35) 52),(R (R Z6889 u21 21) u85 85),(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,(R u115 Z2830 115),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u116 116),Z5558,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1894 u33 33),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨(R Z321 u3 3),Z4389,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5870,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2136,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2136,Z2136⟩,Z3192⟩,⟨⟨Z544,Z4816,Z544,Z544⟩,⟨(R u32 Z1418 32),Z6280,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2327,Z7515,Z2327,Z2327⟩,Z3424⟩,⟨⟨(R u77 Z765 77),Z5157,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1605 96),(R (R Z6736 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z7670 u21 21) u85 85),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3633⟩⟩,⟨⟨⟨Z174,Z3876,Z174,Z174⟩,⟨(R Z1145 u85 85),Z5637,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1970,(R (R Z7108 u21 21) u85 85),Z1970,Z1970⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z351,Z4609,Z351,Z351⟩,⟨Z1327,Z6012,Z1327,Z1327⟩,⟨Z2179,(R Z7288 u74 74),Z2179,Z2179⟩,Z3261⟩,⟨⟨Z588,Z4885,Z588,Z588⟩,⟨(R u96 Z1458 96),Z6440,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7570 u21 21) u85 85) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3465⟩,⟨⟨Z883,Z5288,Z883,Z883⟩,⟨(R u96 Z1652 96),Z6799,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2698 49),(R Z7709 u101 101),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4057,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1194,Z5706,Z1194,Z1194⟩,⟨(R (R Z2026 u99 99) u101 101),(R Z7145 u101 101),(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩,(R Z3099 u116 116)⟩,⟨⟨Z401,Z4735,Z401,Z401⟩,⟨Z1360,(R Z6102 u74 74),Z1360,Z1360⟩,⟨Z2218,(R (R Z7336 u21 21) u85 85),Z2218,Z2218⟩,Z3322⟩,⟨⟨(R u77 Z653 77),Z4924,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1521 32),(R (R Z6468 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),(R Z7610 u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3528⟩,⟨⟨Z967,Z5366,Z967,Z967⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6828 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7825,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3756⟩⟩,⟨⟨⟨Z289,Z4205,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5813,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),(R Z7213 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3130 u57 57)⟩,⟨⟨(R Z482 u9 9),Z4766,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1397,(R (R (R Z6186 u21 21) u74 74) u85 85),Z1397,Z1397⟩,⟨(R u48 Z2259 48),Z7393,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3357⟩,⟨⟨(R Z695 u13 13),Z5052,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1561 96),(R Z6502 u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2474 112),(R (R Z7642 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3574⟩,⟨⟨Z1003,Z5414,Z1003,Z1003⟩,⟨(R (R Z1865 u99 99) u116 116),Z6949,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u52 Z2841 52),Z3800⟩⟩⟩,⟨⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R Z1116 u21 21),Z5563,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1930,(R Z7051 u74 74),Z1930,Z1930⟩,Z2988⟩,⟨⟨Z329,Z4417,Z329,Z329⟩,⟨(R (R Z1302 u81 81) u121 121),Z5956,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2143,(R Z7246 u74 74),Z2143,Z2143⟩,Z3207⟩,⟨⟨Z551,Z4841,Z551,Z551⟩,⟨(R u32 Z1426 32),(R (R Z6353 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u77 Z2334 77),Z7529,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3432⟩,⟨⟨Z777,Z5179,Z777,Z777⟩,⟨(R u32 Z1629 32),Z6744,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u52 Z2646 52),(R (R Z7679 u21 21) u85 85),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3641⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,⟨Z1158,Z5668,Z1158,Z1158⟩,⟨Z1976,(R (R Z7114 u21 21) u85 85),Z1976,Z1976⟩,(R u115 Z3030 115)⟩,⟨⟨Z356,Z4649,Z356,Z356⟩,⟨Z1337,(R Z6036 u74 74),Z1337,Z1337⟩,⟨(R Z2186 u74 74),Z7309,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z600,Z4906,Z600,Z600⟩,⟨(R (R Z1487 u13 13) u21 21),(R (R Z6450 u21 21) u85 85),(R (R Z1487 u13 13) u21 21),(R (R Z1487 u13 13) u21 21)⟩,⟨(R u112 Z2385 112),(R (R Z7575 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3493⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5311,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),Z6811,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2749,Z7732,Z2749,Z2749⟩,Z3697⟩⟩,⟨⟨⟨Z261,Z4077,Z261,Z261⟩,⟨(R Z1198 u85 85),Z5749,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),Z7168,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3104 u116 116)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4742,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1374,(R (R Z6121 u21 21) u85 85),Z1374,Z1374⟩,⟨Z2231,(R (R Z7341 u21 21) u85 85),Z2231,Z2231⟩,Z3326⟩,⟨⟨(R u77 Z659 77),Z4957,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1532 32),(R (R Z6477 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2431 112),Z7616,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3536⟩,⟨⟨(R u115 Z972 115),Z5381,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z6841,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,Z2796,Z3761⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4237,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1236 96),Z5825,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R (R Z7219 u74 74) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z518,Z4775,Z518,Z518⟩,⟨Z1401,(R (R Z6202 u74 74) u101 101),Z1401,Z1401⟩,⟨(R u112 Z2274 112),Z7494,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3384⟩,⟨⟨(R Z723 u74 74),Z5064,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),Z6532,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2478 112),(R (R Z7648 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3594⟩,⟨⟨Z1010,Z5480,Z1010,Z1010⟩,⟨(R Z1870 u116 116),(R (R Z6971 u21 21) u85 85),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2870,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5529,Z1023,Z1023⟩,⟨Z1881,(R (R Z6978 u21 21) u85 85),Z1881,Z1881⟩,(R Z2891 u116 116)⟩,⟨⟨Z308,Z4281,Z308,Z308⟩,⟨(R u96 Z1245 96),Z5840,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7226 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3163⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4785,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1407,(R (R Z6246 u21 21) u85 85),Z1407,Z1407⟩,⟨(R u112 Z2285 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3412⟩,⟨⟨(R Z747 u13 13),Z5082,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1582 32),Z6640,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z7662 u21 21) u85 85) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3866,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1137,Z5576,Z1137,Z1137⟩,⟨Z1950,Z7066,Z1950,Z1950⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z335,Z4497,Z335,Z335⟩,⟨Z1309,(R (R Z5982 u21 21) u85 85),Z1309,Z1309⟩,⟨Z2162,(R (R Z7268 u74 74) u101 101),Z2162,Z2162⟩,Z3235⟩,⟨⟨Z561,Z4868,Z561,Z561⟩,⟨(R u96 Z1444 96),(R (R Z6402 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),Z7549,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5229,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),(R Z6751 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R (R Z7684 u21 21) u85 85),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3649⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3993,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1172 u21 21),Z5683,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1991,(R Z7120 u101 101),Z1991,Z1991⟩,Z3044⟩,⟨⟨Z377,Z4689,Z377,Z377⟩,⟨Z1351,Z6060,Z1351,Z1351⟩,⟨(R u35 Z2200 35),Z7325,(R u35 Z2200 35),(R u35 Z2200 35)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z617 u74 74),Z4916,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u77 Z1502 77),(R (R Z6455 u21 21) u85 85),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2390 112),Z7586,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3501⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5336,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6819 u21 21) u85 85),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R Z2759 u50 50),Z7765,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3706⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4105,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1206 32),Z5775,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),(R Z7181 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3113⟩,⟨⟨(R u65 Z452 65),Z4752,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,Z6154,Z1381,Z1381⟩,⟨(R Z2240 u99 99),Z7352,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3335⟩,⟨⟨(R u77 Z666 77),Z5001,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u96 Z1547 96),(R (R Z6485 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2436 112),(R (R Z7633 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3555⟩,⟨⟨Z990,Z5395,Z990,Z990⟩,⟨(R u52 (R u35 Z1824 35) 52),Z6866,(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,(R Z2810 u51 51),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u116 116),Z5547,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1891,Z6982,Z1891,Z1891⟩,Z2959⟩,⟨⟨Z315,Z4301,Z315,Z315⟩,⟨Z1255,Z5859,Z1255,Z1255⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R Z7231 u21 21) u74 74) u85 85),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3182⟩,⟨⟨Z539,Z4799,Z539,Z539⟩,⟨Z1411,Z6266,Z1411,Z1411⟩,⟨Z2295,(R (R Z7510 u21 21) u85 85),Z2295,Z2295⟩,Z3418⟩,⟨⟨(R u77 Z762 77),Z5126,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1602 96),(R (R Z6719 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2501 49),(R (R (R Z7666 u21 21) u85 85) u101 101),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3619⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3873,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1141,Z5595,Z1141,Z1141⟩,⟨Z1967,Z7105,Z1967,Z1967⟩,Z3006⟩,⟨⟨Z348,Z4573,Z348,Z348⟩,⟨Z1317,Z5992,Z1317,Z1317⟩,⟨Z2168,(R Z7275 u74 74),Z2168,Z2168⟩,Z3251⟩,⟨⟨Z565,Z4880,Z565,Z565⟩,⟨(R u96 Z1451 96),Z6410,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2361 48),Z7566,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5277,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1649 96),(R Z6762 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2687 49),(R Z7689 u101 101),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4037,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1184,Z5696,Z1184,Z1184⟩,⟨Z2023,Z7133,Z2023,Z2023⟩,(R u52 Z3054 52)⟩,⟨⟨Z385,Z4725,Z385,Z385⟩,⟨(R Z1357 u74 74),Z6084,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2208,(R (R Z7332 u21 21) u85 85),Z2208,Z2208⟩,Z3319⟩,⟨⟨(R u77 Z650 77),Z4921,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u77 Z1511 77),(R (R (R Z6464 u21 21) u85 85) u101 101),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2406 48),Z7595,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3508⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5359,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1749,(R (R Z6825 u21 21) u85 85),Z1749,Z1749⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7801 u101 101),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3733⟩⟩,⟨⟨⟨Z283,Z4173,Z283,Z283⟩,⟨(R u32 Z1216 32),Z5794,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3125⟩,⟨⟨Z478,Z4761,Z478,Z478⟩,⟨Z1390,(R Z6182 u74 74),Z1390,Z1390⟩,⟨(R u48 Z2247 48),(R Z7374 u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3351⟩,⟨⟨(R u77 Z670 77),Z5032,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1558 96),(R (R Z6490 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2471 48),(R (R Z7639 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3564⟩,⟨⟨Z995,Z5406,Z995,Z995⟩,⟨(R u52 Z1834 52),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u115 Z2832 115),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3855,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u116 116),Z5560,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1896 u33 33),(R Z7042 u74 74),(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨(R Z322 u3 3),Z4397,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1281,Z5871,Z1281,Z1281⟩,⟨Z2138,(R (R (R Z7236 u21 21) u74 74) u85 85),Z2138,Z2138⟩,Z3193⟩,⟨⟨Z545,Z4817,Z545,Z545⟩,⟨(R u32 Z1419 32),Z6284,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u77 Z2328 77),Z7524,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3427⟩,⟨⟨Z767,Z5164,Z767,Z767⟩,⟨(R u96 Z1606 96),Z6737,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z7671 u21 21) u85 85),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3635⟩⟩,⟨⟨⟨Z177,Z3877,Z177,Z177⟩,⟨Z1147,Z5649,Z1147,Z1147⟩,⟨(R Z1971 u101 101),(R (R (R Z7110 u21 21) u85 85) u101 101),(R Z1971 u101 101),(R Z1971 u101 101)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z352,Z4633,Z352,Z352⟩,⟨Z1329,Z6020,Z1329,Z1329⟩,⟨Z2183,(R Z7290 u74 74),Z2183,Z2183⟩,Z3262⟩,⟨⟨Z590,Z4887,Z590,Z590⟩,⟨Z1466,Z6444,Z1466,Z1466⟩,⟨(R u112 Z2376 112),(R (R Z7571 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3467⟩,⟨⟨Z894,Z5289,Z894,Z894⟩,⟨(R u96 Z1653 96),(R (R Z6806 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2734,(R Z7710 u101 101),Z2734,Z2734⟩,Z3672⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4065,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R Z1195 u85 85),Z5707,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2027 u101 101),(R Z7151 u101 101),(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R Z3100 u116 116)⟩,⟨⟨Z403,Z4736,Z403,Z403⟩,⟨Z1362,Z6108,Z1362,Z1362⟩,⟨Z2219,(R (R Z7338 u21 21) u85 85),Z2219,Z2219⟩,Z3323⟩,⟨⟨(R u77 Z654 77),Z4929,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1522 32),(R (R Z6473 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2428 112),Z7613,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3531⟩,⟨⟨Z968,Z5374,Z968,Z968⟩,⟨(R u35 Z1770 35),(R Z6831 u101 101),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R Z2786 u114 114),Z7827,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3758⟩⟩,⟨⟨⟨Z293,Z4213,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5815,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3135⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4768,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1398,(R (R (R Z6187 u21 21) u74 74) u85 85),Z1398,Z1398⟩,⟨(R u48 Z2261 48),Z7394,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3359⟩,⟨⟨Z697,Z5053,Z697,Z697⟩,⟨Z1572,Z6524,Z1572,Z1572⟩,⟨(R u112 Z2475 112),(R (R (R Z7644 u21 21) u85 85) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3575⟩,⟨⟨(R u52 Z1005 52),Z5416,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z6959 u21 21) u85 85),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R u52 Z2847 52),Z3810⟩⟩⟩,⟨⟨⟨⟨Z158,Z3860,Z158,Z158⟩,⟨(R Z1119 u21 21),Z5564,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1931,(R Z7052 u74 74),Z1931,Z1931⟩,Z2991⟩,⟨⟨Z331,Z4445,Z331,Z331⟩,⟨(R (R Z1304 u81 81) u121 121),Z5958,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2144,(R (R Z7249 u74 74) u101 101),Z2144,Z2144⟩,Z3208⟩,⟨⟨Z556,Z4843,Z556,Z556⟩,⟨(R u32 Z1430 32),(R (R Z6354 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u77 Z2337 77),(R Z7539 u101 101),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5189,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1631 32),Z6746,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u52 Z2647 52),(R (R Z7680 u21 21) u85 85),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3642⟩⟩,⟨⟨⟨Z187,Z3885,Z187,Z187⟩,⟨Z1165,Z5669,Z1165,Z1165⟩,⟨Z1977,(R (R Z7115 u21 21) u85 85),Z1977,Z1977⟩,Z3032⟩,⟨⟨Z357,Z4657,Z357,Z357⟩,⟨Z1338,Z6040,Z1338,Z1338⟩,⟨(R Z2187 u74 74),Z7310,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z612 u74 74),Z4911,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1489 u13 13),(R (R Z6451 u21 21) u85 85),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2386 112),(R (R Z7576 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3495⟩,⟨⟨Z920,Z5330,Z920,Z920⟩,⟨(R u96 Z1657 96),Z6815,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2750,(R Z7744 u101 101),Z2750,Z2750⟩,Z3699⟩⟩,⟨⟨⟨Z262,Z4081,Z262,Z262⟩,⟨Z1199,Z5760,Z1199,Z1199⟩,⟨(R u48 Z2039 48),Z7169,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3105⟩,⟨⟨(R u65 Z446 65),Z4743,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z6122 u21 21) u85 85),Z1375,Z1375⟩,⟨(R Z2236 u99 99),(R (R Z7342 u21 21) u85 85),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3327⟩,⟨⟨(R u77 Z660 77),Z4969,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1533 32),(R (R Z6478 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2432 112),Z7625,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3539⟩,⟨⟨(R u115 Z980 115),Z5389,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z6845,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,Z2797,Z3763⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4241,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1238 96),Z5827,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R Z7220 u74 74),Z2083,Z2083⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z519,Z4776,Z519,Z519⟩,⟨Z1402,(R Z6216 u74 74),Z1402,Z1402⟩,⟨(R u112 Z2275 112),Z7498,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3385⟩,⟨⟨Z724,Z5065,Z724,Z724⟩,⟨(R u32 Z1577 32),Z6560,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2479 112),(R (R Z7649 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3595⟩,⟨⟨Z1016,Z5505,Z1016,Z1016⟩,⟨Z1874,(R (R Z6972 u21 21) u85 85),Z1874,Z1874⟩,Z2876,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,Z5534,Z1027,Z1027⟩,⟨Z1885,(R (R Z6979 u21 21) u85 85),Z1885,Z1885⟩,(R Z2892 u116 116)⟩,⟨⟨Z309,Z4285,Z309,Z309⟩,⟨(R u96 Z1247 96),Z5848,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,(R (R (R Z7227 u21 21) u74 74) u85 85),Z2110,Z2110⟩,Z3176⟩,⟨⟨(R Z535 u9 9),Z4792,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1408,(R (R Z6247 u21 21) u85 85),Z1408,Z1408⟩,⟨(R u112 Z2286 112),(R (R Z7507 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3413⟩,⟨⟨(R Z748 u13 13),Z5086,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1599 96),Z6644,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7663 u21 21) u85 85) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3868,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1138,Z5581,Z1138,Z1138⟩,⟨Z1962,(R (R Z7083 u21 21) u85 85),Z1962,Z1962⟩,(R Z2998 u114 114)⟩,⟨⟨Z340,Z4501,Z340,Z340⟩,⟨Z1312,Z5986,Z1312,Z1312⟩,⟨Z2164,(R (R Z7269 u74 74) u101 101),Z2164,Z2164⟩,Z3248⟩,⟨⟨Z562,Z4870,Z562,Z562⟩,⟨(R u96 Z1445 96),(R (R Z6403 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),Z7550,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3451⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5250,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),(R (R Z7685 u21 21) u85 85),(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3651⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4009,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1174 u21 21),Z5692,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1993,Z7124,Z1993,Z1993⟩,(R u115 Z3045 115)⟩,⟨⟨Z379,Z4709,Z379,Z379⟩,⟨(R Z1354 u74 74),Z6062,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u35 Z2203 35),Z7328,(R u35 Z2203 35),(R u35 Z2203 35)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u77 Z645 77),Z4917,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1504 77),(R (R (R Z6461 u21 21) u85 85) u101 101),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2402 48),Z7587,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3503⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5337,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6821 u21 21) u85 85) u101 101),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2774,Z7766,Z2774,Z2774⟩,Z3708⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4109,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1209 32),Z5776,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),(R Z7184 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3115⟩,⟨⟨Z471,Z4754,Z471,Z471⟩,⟨Z1383,Z6156,Z1383,Z1383⟩,⟨(R Z2241 u99 99),(R Z7354 u101 101),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3337⟩,⟨⟨(R u77 Z667 77),Z5002,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u96 Z1549 96),(R (R Z6486 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7635 u21 21) u85 85) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3559⟩,⟨⟨Z991,Z5401,Z991,Z991⟩,⟨(R u35 Z1825 35),Z6867,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R Z2813 u51 51),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3849,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1038 u116 116),Z5548,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1892 u33 33),(R Z6993 u101 101),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2962⟩,⟨⟨Z316,Z4309,Z316,Z316⟩,⟨(R (R Z1278 u9 9) u57 57),Z5861,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R (R Z7233 u21 21) u74 74) u85 85),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3184⟩,⟨⟨Z541,Z4805,Z541,Z541⟩,⟨Z1412,Z6268,Z1412,Z1412⟩,⟨Z2312,(R (R Z7511 u21 21) u85 85),Z2312,Z2312⟩,Z3420⟩,⟨⟨(R u77 Z763 77),Z5137,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1603 96),(R Z6723 u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7668 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3620⟩⟩,⟨⟨⟨Z172,Z3874,Z172,Z172⟩,⟨(R Z1142 u85 85),Z5597,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1968,Z7106,Z1968,Z1968⟩,Z3009⟩,⟨⟨Z349,Z4577,Z349,Z349⟩,⟨Z1321,(R Z5998 u101 101),Z1321,Z1321⟩,⟨Z2170,(R Z7276 u74 74),Z2170,Z2170⟩,Z3252⟩,⟨⟨Z567,Z4881,Z567,Z567⟩,⟨(R u96 Z1452 96),Z6422,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),(R (R Z7567 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5284,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1650 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2692 49),(R Z7705 u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1191,Z5702,Z1191,Z1191⟩,⟨(R (R Z2024 u99 99) u101 101),Z7135,(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,(R u52 Z3061 52)⟩,⟨⟨Z386,Z4733,Z386,Z386⟩,⟨(R Z1358 u74 74),Z6092,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u35 Z2209 35),(R (R Z7333 u21 21) u85 85),(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3320⟩,⟨⟨(R u77 Z651 77),Z4922,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R Z1514 u85 85),(R (R Z6465 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2408 48),Z7596,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3510⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5360,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z6826 u21 21) u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7812 u101 101),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3735⟩⟩,⟨⟨⟨Z287,Z4177,Z287,Z287⟩,⟨(R u32 Z1218 32),Z5801,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),(R (R Z7207 u74 74) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3126 u57 57)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4762,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1394,(R Z6184 u74 74),Z1394,Z1394⟩,⟨(R u48 Z2248 48),(R Z7375 u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3352⟩,⟨⟨Z671,Z5038,Z671,Z671⟩,⟨(R u96 Z1559 96),(R (R Z6491 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2472 112),(R (R Z7640 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3566⟩,⟨⟨(R u52 Z999 52),Z5407,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1857,(R (R Z6920 u21 21) u85 85),Z1857,Z1857⟩,(R Z2837 u117 117),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3856,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z5561,Z1095,Z1095⟩,⟨(R Z1897 u33 33),(R Z7049 u74 74),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R Z323 u3 3),Z4405,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1283,(R (R Z5907 u21 21) u85 85),Z1283,Z1283⟩,⟨Z2140,(R (R (R Z7237 u21 21) u74 74) u85 85),Z2140,Z2140⟩,Z3202⟩,⟨⟨Z548,Z4818,Z548,Z548⟩,⟨(R u32 Z1420 32),Z6288,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u77 Z2331 77),Z7527,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3428⟩,⟨⟨Z768,Z5168,Z768,Z768⟩,⟨(R u96 Z1607 96),Z6738,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R u115 (R Z2626 u99 99) 115) u116 116),(R (R Z7672 u21 21) u85 85),(R (R u115 (R Z2626 u99 99) 115) u116 116),(R (R u115 (R Z2626 u99 99) 115) u116 116)⟩,Z3637⟩⟩,⟨⟨⟨Z184,Z3878,Z184,Z184⟩,⟨Z1148,Z5657,Z1148,Z1148⟩,⟨(R Z1972 u101 101),(R (R Z7111 u21 21) u85 85),(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z353,Z4637,Z353,Z353⟩,⟨Z1333,Z6022,Z1333,Z1333⟩,⟨(R Z2184 u74 74),(R Z7292 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3264⟩,⟨⟨Z591,Z4900,Z591,Z591⟩,⟨Z1473,Z6448,Z1473,Z1473⟩,⟨(R u112 Z2377 112),(R (R Z7573 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3488⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5290,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1654 96),Z6807,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2736,Z7713,Z2736,Z2736⟩,Z3677⟩⟩,⟨⟨⟨Z247,Z4069,Z247,Z247⟩,⟨(R Z1196 u85 85),Z5713,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2028 u99 99),Z7154,(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z3101⟩,⟨⟨Z404,Z4737,Z404,Z404⟩,⟨Z1368,Z6118,Z1368,Z1368⟩,⟨Z2227,(R (R Z7339 u21 21) u85 85),Z2227,Z2227⟩,Z3324⟩,⟨⟨(R u77 Z657 77),Z4942,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u32 Z1523 32),(R (R Z6474 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2429 112),Z7614,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3533⟩,⟨⟨(R u115 Z969 115),Z5376,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z6835,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨Z2787,Z7828,Z2787,Z2787⟩,Z3759⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4221,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1232 96),Z5816,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R Z7216 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3141⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4769,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1399,(R (R (R Z6188 u21 21) u74 74) u85 85),Z1399,Z1399⟩,⟨(R u112 Z2269 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3375⟩,⟨⟨(R u77 Z705 77),Z5058,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1573 32),Z6526,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2476 112),(R (R Z7645 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3589⟩,⟨⟨(R u52 Z1008 52),Z5453,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6963 u101 101),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,Z2864,Z3813⟩⟩⟩,⟨⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨Z1121,Z5565,Z1121,Z1121⟩,⟨Z1934,(R (R Z7056 u21 21) u85 85),Z1934,Z1934⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨Z332,Z4473,Z332,Z332⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z5964 u74 74),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2145,(R Z7255 u74 74),Z2145,Z2145⟩,Z3210⟩,⟨⟨Z557,Z4848,Z557,Z557⟩,⟨(R u32 Z1431 32),(R (R Z6355 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u77 Z2340 77),(R Z7542 u101 101),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5213,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z6747,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u52 Z2648 52),(R (R Z7681 u21 21) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3644⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3973,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1167,Z5671,Z1167,Z1167⟩,⟨Z1980,(R (R Z7116 u21 21) u85 85),Z1980,Z1980⟩,Z3035⟩,⟨⟨Z359,Z4661,Z359,Z359⟩,⟨Z1340,(R (R Z6053 u21 21) u85 85),Z1340,Z1340⟩,⟨(R Z2188 u74 74),Z7313,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z613 u74 74),Z4912,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1490 u13 13) u21 21),(R (R Z6452 u21 21) u85 85),(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u112 Z2387 112),(R (R Z7577 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3496⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5332,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z6816,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2754,(R Z7746 u101 101),Z2754,Z2754⟩,Z3701⟩⟩,⟨⟨⟨Z263,Z4089,Z263,Z263⟩,⟨(R Z1200 u85 85),Z5764,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2041 48),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3107⟩,⟨⟨(R u65 Z447 65),Z4745,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R Z6123 u21 21) u85 85),Z1376,Z1376⟩,⟨(R Z2237 u99 99),Z7343,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3328⟩,⟨⟨(R u77 Z663 77),Z4971,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u32 Z1534 32),(R (R Z6480 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2433 112),Z7630,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3540⟩,⟨⟨(R u115 Z982 115),Z5391,(R u115 Z982 115),(R u115 Z982 115)⟩,⟨Z1818,(R Z6856 u101 101),Z1818,Z1818⟩,Z2801,Z3764⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4249,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1241 96),Z5832,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R Z7223 u74 74),Z2084,Z2084⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z522,Z4778,Z522,Z522⟩,⟨Z1403,(R Z6224 u74 74),Z1403,Z1403⟩,⟨(R u112 Z2279 112),(R (R Z7501 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3393⟩,⟨⟨Z741,Z5078,Z741,Z741⟩,⟨(R u32 Z1578 32),(R Z6614 u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2480 112),(R (R Z7650 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3596⟩,⟨⟨Z1017,Z5508,Z1017,Z1017⟩,⟨Z1875,(R (R (R Z6974 u21 21) u85 85) u101 101),Z1875,Z1875⟩,Z2882,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31355 ok31355)
