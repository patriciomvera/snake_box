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
private def s25638 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 900806791724818462) (lf 286731) (lf 286731)) (node (lf 131403519221903) (lf 10066599958) (lf 131403519221903) (lf 131403519221903)) (lf 14027399313) (lf 1153058410180837560)) (node (node (lf 9961448981879765196810) (lf 9372026932528314974224) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633258023) (lf 82472499068936) (lf 65424633258023) (lf 65424633258023)) (lf 5973385241) (lf 3326211)) (node (node (lf 118209782210711) (lf 6862999537914772619308) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 8781596013080202592270) (lf 12684992669) (lf 12684992669)) (lf 14967038159) (lf 3391789)) (node (node (lf 98967590600869) (lf 9371864826031473524794) (lf 98967590600869) (lf 98967590600869)) (node (lf 598025) (lf 107763280150566) (lf 598025) (lf 598025)) (lf 1957999) (lf 3260771))) (node (node (node (lf 1188989885655154697) (lf 900815587817930787) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7583703057) (lf 11141390374) (lf 7583703057) (lf 7583703057)) (lf 48933972369477) (lf 138555311210682)) (node (node (lf 9346855575561) (lf 9372026936926361485336) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 7231925392399170682888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 67626341195859) (lf 3244301)) (node (node (lf 972865490711134344) (lf 9371864818334892130348) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819292335) (lf 15838576660) (lf 12819292335) (lf 12819292335)) (lf 2105567) (lf 3522875)) (node (node (lf 819750800968704134) (lf 9371909873022863589454) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1786062) (lf 9003074048749571244070) (lf 1786062) (lf 1786062)) (lf 7584211053) (lf 3195253))) (node (node (node (lf 900812294652559497) (lf 1080976068271767587) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 102816619602099) (lf 14093533217) (lf 102816619602099) (lf 102816619602099)) (lf 9003002018649834406084) (lf 9445872513900345000124)) (node (node (lf 1237139) (lf 9372026940224896368670) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 1125976880844013580) (lf 12416622761) (lf 12416622761)) (lf 6241869901) (lf 3326231)) (node (node (lf 1286173) (lf 9371846805035894243374) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 8707610882799672016918) (lf 2105535) (lf 2105535)) (lf 16510730406) (lf 3227975)) (node (node (lf 97318121808009) (lf 10805641224) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323589) (lf 134153572876356) (lf 130306155323589) (lf 130306155323589)) (lf 1675405039931916340) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 1144050653250650147) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025331) (lf 17249026170) (lf 134702591025331) (lf 134702591025331)) (lf 135804653068499) (lf 2105473)) (node (node (lf 47830836387863) (lf 8043681228427855724584) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845856947) (lf 9529622542) (lf 16845856947) (lf 16845856947)) (lf 16980353181) (lf 3490079)) (node (node (lf 270367) (lf 9372026952319524274228) (lf 270367) (lf 270367)) (node (lf 178126521466949) (lf 7231871364596804927524) (lf 178126521466949) (lf 178126521466949)) (lf 68726792478765) (lf 3424597)) (node (node (lf 846773498580074636) (lf 1157507577135939598) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 137455329034356) (lf 7583965263) (lf 7583965263)) (lf 1684412239320891446) (lf 702645107102547992)))) (node (node (node (node (lf 9597689991) (lf 1144001175226703902) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731410598) (lf 1157522970835828758) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1522266157846528083) (lf 69827377979451)) (node (node (lf 113809185431687) (lf 7600761203478323494936) (lf 113809185431687) (lf 113809185431687)) (node (lf 101717107957927) (lf 8707610875103090622472) (lf 101717107957927) (lf 101717107957927)) (lf 14564384981) (lf 3482023)) (node (node (lf 7896026205551489900690) (lf 7822230229749414133804) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228341815) (lf 1107967979624251412) (lf 4228341815) (lf 4228341815)) (lf 14966972575) (lf 3359023)) (node (node (lf 1368103) (lf 9150548940839411433544) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 134151559610406) (lf 119310502109321) (lf 119310502109321)) (lf 69826438094895) (lf 3211625))) (node (node (node (lf 92918464454791) (lf 1144009971319816227) (lf 92918464454791) (lf 92918464454791)) (node (lf 16174686383) (lf 1157555957258895398) (lf 16174686383) (lf 16174686383)) (lf 48933972254741) (lf 68727732084829)) (node (node (lf 26939175837705) (lf 7896026204447548293148) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 9076599799773481287688) (lf 1515577) (lf 1515577)) (lf 16846135515) (lf 3408145)) (node (node (lf 10671595667) (lf 8855419034664868462636) (lf 10671595667) (lf 10671595667)) (node (lf 17114325167) (lf 16778215444) (lf 17114325167) (lf 17114325167)) (lf 2105565) (lf 3440961)) (node (node (lf 2751782921) (lf 9150666042126304673878) (lf 2751782921) (lf 2751782921)) (node (lf 12249124504285802504204) (lf 9224471006431507546150) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1153054011731837136) (lf 3211639))) (node (node (node (lf 15944059559947) (lf 1117005965339246627) (lf 15944059559947) (lf 15944059559947)) (node (lf 100067639189650) (lf 15839010924) (lf 100067639189650) (lf 100067639189650)) (lf 1098999269653364932) (lf 115457138711704186634616894)) (node (node (lf 1728659) (lf 7895990182247599030312) (lf 1728659) (lf 1728659)) (node (lf 16711622809) (lf 8707610877302113878028) (lf 16711622809) (lf 16711622809)) (lf 6241820701) (lf 3490073)) (node (node (lf 85837127663781805736230924) (lf 9150512897748741242926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 107762206408726) (lf 2105533) (lf 2105533)) (lf 8120770601) (lf 3391821)) (node (node (lf 828759099802157192) (lf 1157540562082611208) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1695823) (lf 130855977467986) (lf 1695823) (lf 1695823)) (lf 139104664330421) (lf 3383707))) (node (node (node (lf 112161730035853) (lf 6862963493724590800912) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702591025317) (lf 1157559257807093828) (lf 134702591025317) (lf 134702591025317)) (lf 999917878962176150) (lf 2105599)) (node (node (lf 1252047979033067543) (lf 7896134297435675148328) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124061) (lf 9076545759876487626766) (lf 4094124061) (lf 4094124061)) (lf 8523604059) (lf 3227941)) (node (node (lf 1319071) (lf 9150485880549023481910) (lf 1319071) (lf 1319071)) (node (lf 13691846853) (lf 115459727441956) (lf 13691846853) (lf 13691846853)) (lf 62129722466349) (lf 3490139)) (node (node (lf 1062952877763625100) (lf 17248141326) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448785) (lf 8781596032871411892274) (lf 5436448785) (lf 5436448785)) (lf 140204310192311) (lf 900803493189935128)))) (node (node (node (node (lf 11208351879) (lf 954855485616750627) (lf 11208351879) (lf 11208351879)) (node (lf 3288719401) (lf 1157559254720086038) (lf 3288719401) (lf 3288719401)) (lf 120410953392339) (lf 69827243499579)) (node (node (lf 113810124955783) (lf 6641602569237720039448) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642841255) (lf 97865662087176) (lf 105015642841255) (lf 105015642841255)) (lf 14564368585) (lf 3178761)) (node (node (lf 1253401) (lf 9150395803058917769260) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 11140382740) (lf 4228309023) (lf 4228309023)) (lf 1056863) (lf 3195187)) (node (node (lf 1324087980348203042) (lf 9372062992111659581512) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 118760746287240) (lf 7748434242956652068902) (lf 118760746287240) (lf 118760746287240)) (lf 17114734831) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 963870381587218467) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 11945787425) (lf 11879653521) (lf 11879653521)) (lf 102762974726248130400518164) (lf 139105067245757)) (node (node (lf 82209907429036952849055752) (lf 9372026939125384740892) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 8781596009781667708936) (lf 8120639541) (lf 8120639541)) (lf 14967070931) (lf 3178773)) (node (node (lf 14698127507) (lf 7600878309163263246382) (lf 14698127507) (lf 14698127507)) (node (lf 1056825) (lf 1071972167417741332) (lf 1056825) (lf 1056825)) (lf 2105553) (lf 3547567)) (node (node (lf 3288670217) (lf 9372063014101892137072) (lf 3288670217) (lf 3288670217)) (node (lf 15906513101) (lf 129754318340146) (lf 15906513101) (lf 15906513101)) (lf 1153054011597390000) (lf 3408249))) (node (node (node (lf 42333143965709) (lf 1117009263874179107) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834789) (lf 17248927854) (lf 33538661834789) (lf 33538661834789)) (lf 65426915254295) (lf 140204578889919)) (node (node (lf 46732801155093) (lf 9297942731852075089960) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091634) (lf 107761535320076) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 14832853205) (lf 3440925)) (node (node (lf 10551960966121102950414) (lf 9150548926545760272430) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1450145) (lf 134150485868566) (lf 1450145) (lf 1450145)) (lf 197920146653224) (lf 3539279)) (node (node (lf 11068316686594672459788) (lf 76974471151628) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448463) (lf 130857722298476) (lf 14027448463) (lf 14027448463)) (lf 138554908508340) (lf 684626310546522128))) (node (node (node (lf 43431850270731) (lf 8855211853688846254096) (lf 43431850270731) (lf 43431850270731)) (node (lf 1098981675520925874) (lf 6124949611188743929864) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1108007568553951382) (lf 3162371)) (node (node (lf 118207768879251) (lf 9150566937645734903848) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107741) (lf 115458251046926) (lf 8389107741) (lf 8389107741)) (lf 6376054815) (lf 3162407)) (node (node (lf 303139) (lf 9371900852629469298742) (lf 303139) (lf 303139)) (node (lf 179226167328840) (lf 135250937036836) (lf 179226167328840) (lf 179226167328840)) (lf 13429734148749316948012) (lf 3408225)) (node (node (lf 61026184060943) (lf 270356) (lf 61026184060943) (lf 61026184060943)) (lf 14027448525) (lf 8121147509) (lf 1080947480969109528)))) (node (node (node (node (lf 22541666230281) (lf 1144006672784883747) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 11006148641) (lf 3288702993) (lf 3288702993)) (lf 117661972979858) (lf 139105067032763)) (node (node (lf 927837190414786694) (lf 7896107267041817853976) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135801968418983) (lf 130851011411976) (lf 135801968418983) (lf 135801968418983)) (lf 14564270233) (lf 3293449)) (node (node (lf 84628054252200188107210760) (lf 7896107278036934131756) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 1107976775717404692) (lf 12819325111) (lf 12819325111)) (lf 106390194915959185433296928) (lf 3391797)) (node (node (lf 12282306727) (lf 9372062994310682837068) (lf 12282306727) (lf 12282306727)) (node (lf 14631420108) (lf 9224254833649393369126) (lf 14631420108) (lf 14631420108)) (lf 17114718415) (lf 3342703))) (node (node (node (lf 900803498022609030) (lf 927851479636181027) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 32439284441139) (lf 13153894433) (lf 32439284441139) (lf 32439284441139)) (lf 134705007206611) (lf 139104664527037)) (node (node (lf 7674566190327676371080) (lf 7896026205547059920926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 78074720927756) (lf 12416639157) (lf 12416639157)) (lf 1794259) (lf 3326229)) (node (node (lf 119857371906194) (lf 7600959373956556062766) (lf 119857371906194) (lf 119857371906194)) (node (lf 1564861) (lf 90170020102166) (lf 1564861) (lf 1564861)) (lf 23757406242) (lf 3293509)) (node (node (lf 101716168335525) (lf 1157502079175065608) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758931085) (lf 137450899849266) (lf 13758931085) (lf 13758931085)) (lf 66528305913909) (lf 3187075))) (node (node (node (lf 9887797121270329483274) (lf 1117024657037197347) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 64324987297813) (lf 16510099574) (lf 64324987297813) (lf 64324987297813)) (lf 7986667543) (lf 9445881521099734106302)) (node (node (lf 1243039680132481045) (lf 8855256902879259574312) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16845873339) (lf 134149814779916) (lf 16845873339) (lf 16845873339)) (lf 16980353237) (lf 3359007)) (node (node (lf 10671546511) (lf 9372062977818008420398) (lf 10671546511) (lf 10671546511)) (node (lf 1613893) (lf 7748434234160559046678) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 3277139)) (node (node (lf 130304007577765) (lf 17248124940) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065200782) (lf 134156391448686) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 69827109511223) (lf 927820693310300176))) (node (node (node (lf 25840603750411) (lf 9371765723749927010320) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 5534662808028219293704) (lf 1499191) (lf 1499191)) (lf 8120901719) (lf 3227907)) (node (node (lf 100615985488019) (lf 9298275998224501112872) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091067) (lf 135249460641806) (lf 16980091067) (lf 16980091067)) (lf 14967070935) (lf 3326247)) (node (node (lf 1315075283132653602) (lf 9150666024534118629430) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1646665) (lf 7748515306650433257508) (lf 1646665) (lf 1646665)) (lf 138554573168844) (lf 3539297)) (node (node (lf 11142328850567662002190) (lf 115457378631700) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 14027432137) (lf 1153058410315284696) (lf 1080949679992365084))))) (node (node (node (node (node (lf 17314365450) (lf 963857187447529502) (lf 17314365450) (lf 17314365450)) (node (lf 105015105872015) (lf 10805755926) (lf 105015105872015) (lf 105015105872015)) (lf 16174948497) (lf 2056315)) (node (node (lf 9961593097067841052682) (lf 5829873772398985314328) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424633258007) (lf 90169080578056) (lf 65424633258007) (lf 65424633258007)) (lf 8120901705) (lf 3350935)) (node (node (lf 118209782145159) (lf 7379508371979579588652) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 747680004065902612) (lf 16980091053) (lf 16980091053)) (lf 17114587351) (lf 3457325)) (node (node (lf 11544101029) (lf 9372026955618059157562) (lf 11544101029) (lf 11544101029)) (node (lf 5973286981) (lf 115459861659686) (lf 5973286981) (lf 5973286981)) (lf 69826572574799) (lf 3309923))) (node (node (node (lf 1188989886728896521) (lf 927837185984806947) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702701) (lf 17248337958) (lf 11879702701) (lf 11879702701)) (lf 64327135158341) (lf 139654822838458)) (node (node (lf 26939175854093) (lf 6715326497336932417564) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925158) (lf 7748434226463977652232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12765696389844770185298) (lf 3293453)) (node (node (lf 972878685320454294) (lf 8043708252224643252268) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819292319) (lf 15972810772) (lf 12819292319) (lf 12819292319)) (lf 1826977) (lf 3350935)) (node (node (lf 1384489) (lf 9372026966613175435342) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9076861025044543668262) (lf 1679437) (lf 1679437)) (lf 7584210993) (lf 3277173))) (node (node (node (lf 1006739467) (lf 1117004865827602467) (lf 1006739467) (lf 1006739467)) (node (lf 100617462112403) (lf 14094180434) (lf 100617462112403) (lf 100617462112403)) (lf 990910679573217476) (lf 9445872513899808129212)) (node (node (lf 12013723795) (lf 6641602578033813061672) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 82472767504396) (lf 12416622745) (lf 12416622745)) (lf 8389369947) (lf 3408153)) (node (node (lf 10478020867438799912972) (lf 9371864819434403758126) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1548473) (lf 9002758787979561713686) (lf 1548473) (lf 1548473)) (lf 8121098313) (lf 3260743)) (node (node (lf 101716168319113) (lf 9127862280) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724033677) (lf 135253084520516) (lf 114912724033677) (lf 114912724033677)) (lf 1675407238955171892) (lf 3416479))) (node (node (node (lf 94568470151309) (lf 5756068777307456864272) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915996995749) (lf 1157559256599134258) (lf 103915996995749) (lf 103915996995749)) (lf 122609976631447) (lf 1056895)) (node (node (lf 47832447000599) (lf 8855337967672552390696) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261234) (lf 82472901722126) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1826911) (lf 3522847)) (node (node (lf 270365) (lf 7896044233139708969014) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 7748380198661611896868) (lf 117111747322053) (lf 117111747322053)) (lf 59930564993069) (lf 3424599)) (node (node (lf 1062952877965025444) (lf 1157516373229092878) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465169) (lf 137455463252086) (lf 5436465169) (lf 5436465169)) (lf 1684415537855774774) (lf 711652306357305368)))) (node (node (node (node (lf 10134560903) (lf 783718697226534947) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410574) (lf 1157540563022135318) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 185823237144659) (lf 68727732002907)) (node (node (lf 96217938927759) (lf 7895909108658213191704) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107957911) (lf 9002758780282980319240) (lf 101717107957911) (lf 101717107957911)) (lf 14564384969) (lf 3514795)) (node (node (lf 7896026202252887867526) (lf 7896017206044386557996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341807) (lf 11006148628) (lf 4228341807) (lf 4228341807)) (lf 17114587295) (lf 3440943)) (node (node (lf 30239724216359) (lf 9150566955237920948296) (lf 30239724216359) (lf 30239724216359)) (node (lf 118761216090308) (lf 135251071254566) (lf 118761216090308) (lf 118761216090308)) (lf 13503584177088541573198) (lf 3309929))) (node (node (node (lf 110510650499207) (lf 963869282075574307) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686313) (lf 1157559255793827878) (lf 11879686313) (lf 11879686313)) (lf 51132995510293) (lf 114852675792889672658288700)) (node (node (lf 44531361882121) (lf 9371765730346996776988) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655849) (lf 7748515291257270468616) (lf 3825655849) (lf 3825655849)) (lf 1810651) (lf 3440913)) (node (node (lf 12550660253) (lf 9150666019036560490540) (lf 12550660253) (lf 12550660253)) (node (lf 17114325151) (lf 945853783786012692) (lf 17114325151) (lf 17114325151)) (lf 1777873) (lf 3473729)) (node (node (lf 26940786647049) (lf 9372026971011221946454) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285601103884) (lf 9224480013630762303526) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1153054011731837104) (lf 3252619))) (node (node (node (lf 24740957888523) (lf 1144027563506122787) (lf 24740957888523) (lf 24740957888523)) (node (lf 102266662445202) (lf 17248911468) (lf 102266662445202) (lf 102266662445202)) (lf 1098999269854716100) (lf 115457138711704186097745982)) (node (node (lf 14161436819) (lf 8043564134837543878696) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 9076545758776975998988) (lf 1531963) (lf 1531963)) (lf 8389369933) (lf 3522841)) (node (node (lf 990895282853224588) (lf 9298086850338686091310) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 115458787917846) (lf 1515697) (lf 1515697)) (lf 197920146980936) (lf 3457357)) (node (node (lf 1417261) (lf 1157554855733985288) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 134154512400466) (lf 7449731087) (lf 7449731087)) (lf 138555110105300) (lf 3408255))) (node (node (node (lf 918828892453732493) (lf 7379472327789397770256) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460773) (lf 1157555960211685458) (lf 134702859460773) (lf 134702859460773)) (lf 9076798002144061571222) (lf 2105597)) (node (node (lf 1252047979033116695) (lf 8855401018067335692328) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074925) (lf 9224119712466432475150) (lf 4094074925) (lf 4094074925)) (lf 6376087583) (lf 3260709)) (node (node (lf 1319069) (lf 9371846809433940754486) (lf 1319069) (lf 1319069)) (node (lf 14228717765) (lf 129753378816036) (lf 14228717765) (lf 14228717765)) (lf 68726792233005) (lf 3539291)) (node (node (lf 8707709976289488437388) (lf 1157555955648282638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965257) (lf 9076870038840868192306) (lf 7583965257) (lf 7583965257)) (lf 16577650871) (lf 927825091356811288)))) (node (node (node (node (lf 11208417415) (lf 963862685005709347) (lf 11208417415) (lf 11208417415)) (node (lf 3288719377) (lf 1107974029086474262) (lf 3288719377) (lf 3288719377)) (lf 118211795902611) (lf 67627146502203)) (node (node (lf 113811198828687) (lf 7822194189957278826520) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642841239) (lf 107761266884616) (lf 105015642841239) (lf 105015642841239)) (lf 16711885013) (lf 3211529)) (node (node (lf 13745439023113) (lf 9371756731943835041836) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 882796790993436692) (lf 4228243487) (lf 4228243487)) (lf 778273) (lf 3277107)) (node (node (lf 100617059377319) (lf 9371900864724097204300) (lf 100617059377319) (lf 100617059377319)) (node (lf 118761216090248) (lf 7748515307749944885286) (lf 118761216090248) (lf 118761216090248)) (lf 16175194319) (lf 3244399))) (node (node (node (lf 110512261177481) (lf 1080963973643681827) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 11946696754) (lf 16174686377) (lf 16174686377)) (lf 119311307530437) (lf 139105067180253)) (node (node (lf 79724190736521) (lf 6641602572536254922782) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825541145) (lf 9076870015751124008968) (lf 3825541145) (lf 3825541145)) (lf 16846151899) (lf 3195157)) (node (node (lf 14698143891) (lf 7896026214343152943150) (lf 14698143891) (lf 14698143891)) (node (lf 401441) (lf 1098993765584617492) (lf 401441) (lf 401441)) (lf 1712289) (lf 3178821)) (node (node (lf 3825541129) (lf 9372081028500401651824) (lf 3825541129) (lf 3825541129)) (node (lf 14027432077) (lf 130853829984306) (lf 14027432077) (lf 14027432077)) (lf 2007157) (lf 3424633))) (node (node (node (lf 42334217707533) (lf 1080981565829988387) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 16375513121) (lf 29140480991253) (lf 29140480991253)) (lf 7986667603) (lf 140204578824383)) (node (node (lf 46732801187861) (lf 9371729708147047514152) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414197357364871227) (lf 115458116829196) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 14832853197) (lf 3473693)) (node (node (lf 10551960982613844549654) (lf 9371909855430677545006) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105521) (lf 135249997512726) (lf 2105521) (lf 2105521)) (lf 7449976939) (lf 3162451)) (node (node (lf 11068532865974057410572) (lf 1157507577001721868) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16040845519) (lf 134156257230956) (lf 16040845519) (lf 16040845519)) (lf 1135043461982617780) (lf 756683904920084496))) (node (node (node (lf 25840603766799) (lf 9150359758868735950864) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098979476296319140) (lf 76974940848136) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1777753) (lf 3187075)) (node (node (lf 100615985504407) (lf 9150666016837537234984) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 129751902421006) (lf 12685107381) (lf 12685107381)) (lf 8523604047) (lf 3211559)) (node (node (lf 319523) (lf 8855401025763917086774) (lf 319523) (lf 319523)) (node (lf 21878128712) (lf 137449960325156) (lf 21878128712) (lf 21878128712)) (lf 13429788191944845393964) (lf 3440993)) (node (node (lf 61026049777679) (lf 1318932) (lf 61026049777679) (lf 61026049777679)) (lf 14027448521) (lf 113643749955258445950812216) (lf 1116976278524944408)))) (node (node (node (node (lf 40133852274697) (lf 918828887084204067) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 11007172644) (lf 7583703085) (lf 7583703085)) (lf 119860996235410) (lf 140204578660539)) (node (node (lf 927837191354318991) (lf 9371864807339775852568) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135801968418967) (lf 134149546344456) (lf 135801968418967) (lf 135801968418967)) (lf 16711884953) (lf 3326217)) (node (node (lf 84628054252200188107194376) (lf 8043681230626878980140) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 11945787412) (lf 12819325103) (lf 12819325103)) (lf 1827037) (lf 3424565)) (node (node (lf 11342766215) (lf 9372081008709192351820) (lf 11342766215) (lf 11342766215)) (node (lf 14631420108) (lf 8707809049979369701414) (lf 14631420108) (lf 14631420108)) (lf 16040714415) (lf 3408241))) (node (node (node (lf 900812294115631238) (lf 1080973869248479267) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1378131176279400482) (lf 13154656324) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 134704470319301) (lf 139104664395965)) (node (node (lf 7674638256168252850316) (lf 8855256897381701435422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9395404812) (lf 12416639145) (lf 12416639145)) (lf 16846119123) (lf 3211543)) (node (node (lf 119859250970780) (lf 7896107279136445759534) (lf 119859250970780) (lf 119859250970780)) (node (lf 1564857) (lf 6567779563046216957974) (lf 1564857) (lf 1564857)) (lf 2023663) (lf 3342661)) (node (node (lf 92919941079177) (lf 141296371138568) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611405) (lf 115461874925636) (lf 15906611405) (lf 15906611405)) (lf 68727329169461) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 1135039055815114787) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 17248993398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 103367511432038939215151126) (lf 9445881521099733975230)) (node (node (lf 1243039680132513813) (lf 9150404808059149271080) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325107) (lf 135249326424076) (lf 12819325107) (lf 12819325107)) (lf 14832803997) (lf 3408159)) (node (node (lf 14966579351) (lf 9371765743541136310324) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 8707745990788493377558) (lf 46734412161093) (lf 46734412161093)) (lf 68727060930667) (lf 3293523)) (node (node (lf 103915460010125) (lf 882782501436162060) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 135255903092846) (lf 1712209) (lf 1712209)) (lf 66528440148023) (lf 1080943082922598416))) (node (node (node (lf 43432789794827) (lf 7896107262643771342864) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772796967) (lf 78074452492296) (lf 31339772796967) (lf 31339772796967)) (lf 5973401625) (lf 3260675)) (node (node (lf 118208171532435) (lf 9372062974519473537064) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 137448483930126) (lf 12685058221) (lf 12685058221)) (lf 14967070927) (lf 3375401)) (node (node (lf 1315079681179164706) (lf 9372026953419035902006) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 598085) (lf 9076680879959936892964) (lf 598085) (lf 598085)) (lf 138554573168812) (lf 3162467)) (node (node (lf 91277957943850287122137102) (lf 141303082745876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16174948557) (lf 1153058410315284664) (lf 1116978477548199964))))) (node (node (node (node (node (lf 1204359) (lf 1080950779503992862) (lf 1204359) (lf 1204359)) (node (lf 131404458745999) (lf 10067386390) (lf 131404458745999) (lf 131404458745999)) (lf 1728595) (lf 69827377979499)) (node (node (lf 9961593105863934074890) (lf 6715317487938654404632) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65424633159703) (lf 91268592222216) (lf 65424633159703) (lf 65424633159703)) (lf 5973286937) (lf 3416479)) (node (node (lf 6715326495144419672198) (lf 7527082324569524437036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091037) (lf 10066509844) (lf 16980091037) (lf 16980091037)) (lf 14967038111) (lf 3506477)) (node (node (lf 12080971941) (lf 9371864833728054919240) (lf 12080971941) (lf 12080971941)) (node (lf 4899512329) (lf 129753513033766) (lf 4899512329) (lf 4899512329)) (lf 69826572574767) (lf 3342691))) (node (node (node (lf 1188989886728962057) (lf 1080959575597105187) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702697) (lf 1157522971909570598) (lf 11879702697) (lf 11879702697)) (lf 46734814781461) (lf 2072701)) (node (node (lf 44531361898509) (lf 7895918118056491204636) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 8707664918298619166728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1558312547588472923) (lf 3211535)) (node (node (lf 7969822190145161576584) (lf 8855392013067104190508) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 16375513108) (lf 17114325175) (lf 17114325175)) (lf 1810649) (lf 3375425)) (node (node (lf 22542605918217) (lf 9150548947436481200212) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 9224434977634488516646) (lf 59928551661581) (lf 59928551661581)) (lf 111225898279995991998988336) (lf 3309941))) (node (node (node (lf 146235986116619) (lf 1135019264605519907) (lf 146235986116619) (lf 146235986116619)) (node (lf 102816485367955) (lf 17248698450) (lf 102816485367955) (lf 102816485367955)) (lf 1098999269854716114) (lf 9445872510601273245884)) (node (node (lf 14161207443) (lf 7379481348182792060968) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 90169349013516) (lf 16711622837) (lf 16711622837)) (lf 6241869853) (lf 3424537)) (node (node (lf 10478164998020239958036) (lf 7896134300734210031662) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1548465) (lf 9076545764274534137878) (lf 1548465) (lf 1548465)) (lf 8121098281) (lf 3293511)) (node (node (lf 828759099802173604) (lf 1157532865501102088) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 130305886822541) (lf 137452107808836) (lf 130305886822541) (lf 130305886822541)) (lf 139104933028053) (lf 3473789))) (node (node (node (lf 112160656195725) (lf 7379400270195359711248) (lf 112160656195725) (lf 112160656195725)) (node (lf 134702859460787) (lf 1157560356110778418) (lf 134702859460787) (lf 134702859460787)) (lf 135804116164759) (lf 1056889)) (node (node (lf 47832447049751) (lf 9371846801737359360040) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 90169483231246) (lf 1548349) (lf 1548349)) (lf 6376087639) (lf 3178789)) (node (node (lf 270361) (lf 7896107283534492270646) (lf 270361) (lf 270361)) (node (lf 116561924391109) (lf 97867541135396) (lf 116561924391109) (lf 116561924391109)) (lf 68727060930637) (lf 3359067)) (node (node (lf 1062946280693858444) (lf 9529729038) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448841) (lf 8781532982476628590642) (lf 5436448841) (lf 5436448841)) (lf 17114800375) (lf 810731499300347928)))) (node (node (node (node (lf 11208302727) (lf 900812289282998307) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 1157554856673509398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 185823505580115) (lf 68727731871803)) (node (node (lf 113810124972175) (lf 8855148807692109463576) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107859607) (lf 9076545756577952743432) (lf 101717107859607) (lf 101717107859607)) (lf 16711885015) (lf 3547567)) (node (node (lf 7896026205551489900678) (lf 8043591158634331406380) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341791) (lf 945846087204503572) (lf 4228341791) (lf 4228341791)) (lf 778333) (lf 3522863)) (node (node (lf 1324083581899038754) (lf 9372026963314640552008) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 972891882211803272) (lf 137450094542886) (lf 972891882211803272) (lf 972891882211803272)) (lf 13503521126143666798638) (lf 3342697))) (node (node (node (lf 110512261111943) (lf 900819985864507427) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686289) (lf 1157560355305472038) (lf 11879686289) (lf 11879686289)) (lf 64327135043605) (lf 114852675792886373586534460)) (node (node (lf 82209907429036952849072140) (lf 7896107269240841109532) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 8781532959386884407304) (lf 8120639543) (lf 8120639543)) (lf 14967070931) (lf 3457297)) (node (node (lf 14698143901) (lf 9372026947921477763116) (lf 14698143901) (lf 14698143901)) (node (lf 516145) (lf 1107983372787269652) (lf 516145) (lf 516145)) (lf 2105561) (lf 3506497)) (node (node (lf 31338833158153) (lf 9298276023513268551766) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114897932) (lf 107764085456946) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9445818464107209818288) (lf 3277175))) (node (node (node (lf 42334217674763) (lf 963886874261880867) (lf 42334217674763) (lf 42334217674763)) (node (lf 102266796662930) (lf 15972810785) (lf 102266796662930) (lf 102266796662930)) (lf 1761367) (lf 115457138711701987074490430)) (node (node (lf 29139004497941) (lf 8855220874082240544808) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232307) (lf 9224119711366920847372) (lf 67624059232307) (lf 67624059232307)) (lf 6241755165) (lf 3375389)) (node (node (lf 1302559) (lf 9371873826633658515502) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 129752439291926) (lf 1515681) (lf 1515681)) (lf 197920146980904) (lf 3490125)) (node (node (lf 59926403915789) (lf 1157555955245629448) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879407095822) (lf 135254024044626) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 138555110105268) (lf 3506559))) (node (node (node (lf 1171471) (lf 7895981161854204739600) (lf 1171471) (lf 1171471)) (node (lf 846777897163571364) (lf 1157559258746617938) (lf 846777897163571364) (lf 846777897163571364)) (lf 1108004270019068054) (lf 2105593)) (node (node (lf 87421443301523) (lf 9150548923247225389096) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 97866064740366) (lf 8389107765) (lf 8389107765)) (lf 6376054863) (lf 3309861)) (node (node (lf 1319065) (lf 9371864823832450269238) (lf 1319065) (lf 1319065)) (node (lf 14228750533) (lf 130852890460196) (lf 14228750533) (lf 14228750533)) (lf 13429788193594314408012) (lf 3318163)) (node (node (lf 1433647) (lf 91270269943828) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 9076743947946906239044) (lf 5436416017) (lf 5436416017)) (lf 1144050661371592886) (lf 954846689523687448)))) (node (node (node (node (lf 747680011046158471) (lf 1080956277062172707) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 7583703087) (lf 1157560354231730198) (lf 7583703087) (lf 7583703087)) (lf 119861130461395) (lf 13946297033705294348346)) (node (node (lf 783713206245908614) (lf 8855256894083166552088) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322675) (lf 115457848393736) (lf 135802505322675) (lf 135802505322675)) (lf 14564368537) (lf 3227913)) (node (node (lf 48932092846101) (lf 9371765739143089799212) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341871) (lf 945847186716147732) (lf 8523341871) (lf 8523341871)) (lf 761945) (lf 3309875)) (node (node (lf 96218610196615) (lf 9371927886321861476428) (lf 96218610196615) (lf 96218610196615)) (node (lf 972891882211803272) (lf 9002893904764476096550) (lf 972891882211803272) (lf 972891882211803272)) (lf 140203907735727) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 1116992771199516707) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686353) (lf 11946434610) (lf 16174686353) (lf 16174686353)) (lf 134704738771155) (lf 139105067180221)) (node (node (lf 97316511015049) (lf 8043555122140730982430) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639529) (lf 9224443968341068857352) (lf 8120639529) (lf 8120639529)) (lf 1827035) (lf 3277077)) (node (node (lf 14698373279) (lf 9150404811357684154414) (lf 14698373279) (lf 14698373279)) (node (lf 1056817) (lf 1108000964973576212) (lf 1056817) (lf 1056817)) (lf 9445732885817342951584) (lf 3195205)) (node (node (lf 89462576903014139050622984) (lf 141303082745889) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14832738501) (lf 134152364916786) (lf 14832738501) (lf 14832738501)) (lf 68727597867093) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 1117010363385823267) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412517) (lf 17248977012) (lf 64324987412517) (lf 64324987412517)) (lf 5839151127) (lf 140203773386943)) (node (node (lf 1243022086335823893) (lf 7379517376979811090472) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107379) (lf 129751768203276) (lf 12685107379) (lf 12685107379)) (lf 16980353243) (lf 3490077)) (node (node (lf 10551960982613844549646) (lf 9150666020136072118318) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105505) (lf 137449020801046) (lf 2105505) (lf 2105505)) (lf 8255283307) (lf 3195219)) (node (node (lf 90673421238059478307602444) (lf 9395511308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972559) (lf 135255768875116) (lf 14966972559) (lf 14966972559)) (lf 2023543) (lf 774698303698001936))) (node (node (node (lf 43432789811215) (lf 7895990169053459496976) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675319574692) (lf 8707493781512778776584) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 5973401685) (lf 3195139)) (node (node (lf 118208171548823) (lf 9298239969427482083368) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 130851414065166) (lf 12685107373) (lf 12685107373)) (lf 6375989279) (lf 3260711)) (node (node (lf 417827) (lf 9150548930943806783542) (lf 417827) (lf 417827)) (node (lf 21878194248) (lf 7231925407792333471780) (lf 21878194248) (lf 21878194248)) (lf 139104396091597) (lf 3490145)) (node (node (lf 61027123585039) (lf 1056788) (lf 61027123585039) (lf 61027123585039)) (lf 16174948559) (lf 136905775554777) (lf 1134990677302861848)))) (node (node (node (node (lf 40134926082057) (lf 1080958476085461027) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670225) (lf 17248321572) (lf 3288670225) (lf 3288670225)) (lf 119861130453138) (lf 139654890217690)) (node (node (lf 927837191354310790) (lf 8855401009271242670104) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015642742935) (lf 135249057988616) (lf 105015642742935) (lf 105015642742935)) (lf 9150562459341049888920) (lf 3457291)) (node (node (lf 119307280507017) (lf 8855337969871575646252) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325087) (lf 13153894420) (lf 12819325087) (lf 12819325087)) (lf 1827033) (lf 3359031)) (node (node (lf 12282355879) (lf 8855401038958056620110) (lf 12282355879) (lf 12282355879)) (node (lf 1687756) (lf 9002956955159259398182) (lf 1687756) (lf 1687756)) (lf 1144046262788145326) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 1117002666804314147) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1378133375302656034) (lf 13154394180) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 134704738771141) (lf 139104127525053)) (node (node (lf 7674638256168252850312) (lf 9371864810638310735902) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 882782497342128140) (lf 12416639129) (lf 12416639129)) (lf 2056411) (lf 3277079)) (node (node (lf 119859250954386) (lf 8855337970971087274030) (lf 119859250954386) (lf 119859250954386)) (node (lf 1564849) (lf 91269531746326) (lf 1564849) (lf 1564849)) (lf 1958055) (lf 3162439)) (node (node (lf 97318121824393) (lf 1157516372826439688) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 129755526299716) (lf 14832738445) (lf 14832738445)) (lf 1675407239156768852) (lf 3244411))) (node (node (node (lf 112710479126669) (lf 1144046255204073507) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593222676) (lf 16778215457) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 135804250415315) (lf 9445881521099197104318)) (node (node (lf 1237015) (lf 9371765736944066543656) (lf 1237015) (lf 1237015)) (node (lf 138001528610995) (lf 137448349712396) (lf 138001528610995) (lf 138001528610995)) (lf 16980353229) (lf 3440927)) (node (node (lf 12819095695) (lf 7822338320538517733428) (lf 12819095695) (lf 12819095695)) (node (lf 178125984563269) (lf 8781532967083465801750) (lf 178125984563269) (lf 178125984563269)) (lf 62129722712109) (lf 3342675)) (node (node (lf 130304812884133) (lf 1157554856002420748) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465229) (lf 137454926381166) (lf 5436465229) (lf 5436465229)) (lf 69826975031351) (lf 1116971880478433296))) (node (node (node (lf 43433863536651) (lf 9371864802941729341456) (lf 43433863536651) (lf 43433863536651)) (node (lf 34638307680295) (lf 6567680476157833232392) (lf 34638307680295) (lf 34638307680295)) (lf 5973385289) (lf 3293443)) (node (node (lf 100615985488007) (lf 6641611587432091074604) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 8707664921597154050062) (lf 12685058205) (lf 12685058205)) (lf 17114587355) (lf 3424553)) (node (node (lf 1315079681447600162) (lf 9372062982216054931510) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 4899512329) (lf 9076743930354720194596) (lf 4899512329) (lf 4899512329)) (lf 131957301805228) (lf 3195235)) (node (node (lf 97318524477583) (lf 141303619682324) (lf 97318524477583) (lf 97318524477583)) (lf 14027432081) (lf 9445854497302812229816) (lf 1134992876326117404))))) (node (node (node (node (node (lf 1196166) (lf 1116979577059827742) (lf 1196166) (lf 1196166)) (node (lf 855780697969049742) (lf 17248206870) (lf 855780697969049742) (lf 855780697969049742)) (lf 50033618231379) (lf 69827377979483)) (node (node (lf 9961593105864873598986) (lf 7379400274593406222360) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93694038668630720082395158) (lf 7231871349203642138632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8120901657) (lf 3449251)) (node (node (lf 7895918115861830975622) (lf 7600869300864496861228) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 945838390622994452) (lf 1564735) (lf 1564735)) (lf 17114587343) (lf 3522861)) (node (node (lf 12081004709) (lf 8855401035659521736776) (lf 12081004709) (lf 12081004709)) (node (lf 114912455598217) (lf 130853024677926) (lf 114912455598217) (lf 114912455598217)) (lf 62129856700463) (lf 3178857))) (node (node (node (lf 9740205152083657228297) (lf 1116988373152940067) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 11879702673) (lf 1157540564095877158) (lf 11879702673) (lf 11879702673)) (lf 64327135158293) (lf 68727732084845)) (node (node (lf 26939175854089) (lf 6641602571436743295004) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 8781451894593591590920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832853203) (lf 3244303)) (node (node (lf 972878685320454280) (lf 9371909854331165917228) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 16509747220) (lf 12819226783) (lf 12819226783)) (lf 1810641) (lf 3408193)) (node (node (lf 2751782949) (lf 9372026969911710318676) (lf 2751782949) (lf 2751782949)) (node (lf 12249052440094493409292) (lf 9076897053841562697766) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 132507192107185) (lf 3342709))) (node (node (node (lf 1155085) (lf 1080977167783411747) (lf 1155085) (lf 1155085)) (node (lf 102266796671155) (lf 15838576673) (lf 102266796671155) (lf 102266796671155)) (lf 1098997070630109380) (lf 69827243729007)) (node (node (lf 1466515) (lf 7600842277067709333544) (lf 1466515) (lf 1466515)) (node (lf 12416524441) (lf 91268860657676) (lf 12416524441) (lf 12416524441)) (lf 6241820749) (lf 3473689)) (node (node (lf 10478164998020239958028) (lf 8855364992568851546158) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548449) (lf 97866601611286) (lf 1548449) (lf 1548449)) (lf 7583899689) (lf 3342663)) (node (node (lf 828759099802173576) (lf 945830697196208136) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8707854109071898083468) (lf 129756465823826) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905641074869) (lf 3359103))) (node (node (node (lf 112161729937549) (lf 6641602564839673528336) (lf 112161729937549) (lf 112161729937549)) (node (lf 134702322573477) (lf 1157562555134066738) (lf 134702322573477) (lf 134702322573477)) (lf 1108007568621101266) (lf 1056881)) (node (node (lf 1252047977422454807) (lf 9371864816135868874792) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124077) (lf 91268994875406) (lf 4094124077) (lf 4094124077)) (lf 6376087631) (lf 3195173)) (node (node (lf 270353) (lf 8855337975369133785142) (lf 270353) (lf 270353)) (node (lf 116561924391109) (lf 107763145932836) (lf 116561924391109) (lf 116561924391109)) (lf 68727060930605) (lf 3391835)) (node (node (lf 1062952877965025420) (lf 10805690382) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965261) (lf 8707809056576439468082) (lf 7583965261) (lf 7583965261)) (lf 140204444672215) (lf 819738698689306648)))) (node (node (node (node (lf 10134610055) (lf 927833887449874467) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 1157555956185153558) (lf 3288719405) (lf 3288719405)) (lf 185823505596499) (lf 69827243630683)) (node (node (lf 113811198713999) (lf 7379454317788934766616) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669463) (lf 9224119709167897591816) (lf 135802102669463) (lf 135802102669463)) (lf 14564384921) (lf 3383707)) (node (node (lf 7896026205551422750854) (lf 8855247897879028072492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341883) (lf 1107975676205760532) (lf 8523341883) (lf 8523341883)) (lf 778329) (lf 3162419)) (node (node (lf 1324087979945549858) (lf 9298276015816687157320) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 114362699776136) (lf 7231925408891845099558) (lf 114362699776136) (lf 114362699776136)) (lf 13503584176538449985582) (lf 3178861))) (node (node (node (lf 92919001391241) (lf 954863182198259747) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686381) (lf 1157562554328760358) (lf 16174686381) (lf 16174686381)) (lf 102762089264516544363790356) (lf 139105067245805)) (node (node (lf 82209907429036952849072136) (lf 9371864809538799108124) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 9076680864566774104072) (lf 3825639449) (lf 3825639449)) (lf 138003676356819) (lf 3522833)) (node (node (lf 12550643859) (lf 9372080991117006307372) (lf 12550643859) (lf 12550643859)) (node (lf 516129) (lf 1107993268392067092) (lf 516129) (lf 516129)) (lf 1777825) (lf 3522881)) (node (node (lf 2751766537) (lf 9372026973210245202010) (lf 2751766537) (lf 2751766537)) (node (lf 14027432133) (lf 115460666966066) (lf 14027432133) (lf 14027432133)) (lf 1153054011731607728) (lf 3309943))) (node (node (node (lf 24740957921293) (lf 1080980466318344227) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 15973228654) (lf 1482805) (lf 1482805)) (lf 65426915254355) (lf 140204578889951)) (node (node (lf 46731190542357) (lf 9150368779262130241576) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450035) (lf 97865930522636) (lf 67624193450035) (lf 67624193450035)) (lf 8389369885) (lf 3391773)) (node (node (lf 34636696838159) (lf 8855401021365870575662) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105529) (lf 130851950936086) (lf 2105529) (lf 2105529)) (lf 197919609782312) (lf 3539277)) (node (node (lf 59927477723149) (lf 1157559253780561928) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040730831) (lf 137453047332946) (lf 16040730831) (lf 16040730831)) (lf 136355885252788) (lf 3539327))) (node (node (node (lf 25839664226315) (lf 8043555114444149587984) (lf 25839664226315) (lf 25839664226315)) (node (lf 9002857885867424759972) (lf 1157560360137310318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108007568621101206) (lf 2105585)) (node (node (lf 100615582834835) (lf 8855419032465845207080) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 107761669537806) (lf 8389107757) (lf 8389107757)) (lf 8523604055) (lf 3326245)) (node (node (lf 1319057) (lf 7896134305132256542774) (lf 1319057) (lf 1319057)) (node (lf 5839118409) (lf 134151425392676) (lf 5839118409) (lf 5839118409)) (lf 13429788193594314407980) (lf 3375457)) (node (node (lf 61026184060967) (lf 141298384551956) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965201) (lf 9224480030123436720196) (lf 7583965201) (lf 7583965201)) (lf 2039929) (lf 963853888912646168)))) (node (node (node (node (lf 1122313) (lf 1116985074618007587) (lf 1122313) (lf 1122313)) (node (lf 3288703017) (lf 1157562553255018518) (lf 3288703017) (lf 3288703017)) (lf 981902380739747986) (lf 140204713140443)) (node (node (lf 927828394321764486) (lf 9371765728147973521432) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 100617327796375) (lf 129751499767816) (lf 100617327796375) (lf 100617327796375)) (lf 16711885001) (lf 3260681)) (node (node (lf 84628054252200188107210772) (lf 7379535393577343860780) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341855) (lf 1098969576328445972) (lf 8523341855) (lf 8523341855)) (lf 663585) (lf 3326259)) (node (node (lf 11745435815) (lf 9372026965513663807564) (lf 11745435815) (lf 11745435815)) (node (lf 14698537165) (lf 9076680881059448520742) (lf 14698537165) (lf 14698537165)) (lf 132507191861423) (lf 3309935))) (node (node (node (lf 756688309946753158) (lf 1144014369366392867) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1466419) (lf 17248436274) (lf 1466419) (lf 1466419)) (lf 121510330785989) (lf 139105067049149)) (node (node (lf 6493974569610265067656) (lf 7895990176750040891422) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 9224479997138087886856) (lf 8120639513) (lf 8120639513)) (lf 16846119123) (lf 3293461)) (node (node (lf 102265185861778) (lf 7600896323561772761134) (lf 102265185861778) (lf 102265185861778)) (node (lf 96718788214909369626001440) (lf 1108019656671526932) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 876579) (lf 3260741)) (node (node (lf 97318121824421) (lf 725156514947497992) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480325) (lf 135251876560946) (lf 15906480325) (lf 15906480325)) (lf 68727597867061) (lf 3506553))) (node (node (node (lf 9887797112474236461066) (lf 1144031961552699427) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64324987412501) (lf 16509747233) (lf 64324987412501) (lf 64324987412501)) (lf 65426781003799) (lf 9445881521099734106334)) (node (node (lf 1243039678521868309) (lf 7896026211044618059816) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 138001394393267) (lf 130851279847436) (lf 138001394393267) (lf 138001394393267)) (lf 14832804045) (lf 3522845)) (node (node (lf 86441664369572614550765582) (lf 9372026949020989390894) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 7231925400095752077334) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8255299691) (lf 3227987)) (node (node (lf 97318390243469) (lf 10805673996) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714383) (lf 137454792163436) (lf 16040714383) (lf 16040714383)) (lf 69827109511255) (lf 900799095143424016))) (node (node (node (lf 43433863553039) (lf 7896026197850478526480) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 8781280757807751200776) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 5973401673) (lf 3219847)) (node (node (lf 118209782161559) (lf 9372026945722454507560) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 134149948997646) (lf 12685107357) (lf 12685107357)) (lf 8523603999) (lf 3309863)) (node (node (lf 1351717) (lf 9298122883533751631926) (lf 1351717) (lf 1351717)) (node (lf 21878194254) (lf 7748434241857140441124) (lf 21878194254) (lf 21878194254)) (lf 139104127393965) (lf 3514795)) (node (node (lf 11142112670088899641358) (lf 2105364) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14027448465) (lf 136905775554745) (lf 1143997876691820568)))) (node (node (node (node (lf 1188972293469110281) (lf 1135001672419213347) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7583703081) (lf 11140382753) (lf 7583703081) (lf 7583703081)) (lf 1744981) (lf 139654890217658)) (node (node (lf 1187857) (lf 9150548914451132366872) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 137448081276936) (lf 135802505322647) (lf 135802505322647)) (lf 1794139) (lf 3195149)) (node (node (lf 828750302635278472) (lf 9150485875051465343020) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325179) (lf 14093533204) (lf 17114325179) (lf 17114325179)) (lf 1827025) (lf 3424567)) (node (node (lf 12282290311) (lf 9150548944137946316878) (lf 12282290311) (lf 12282290311)) (node (lf 1786060) (lf 9076743931454231822374) (lf 1786060) (lf 1786060)) (lf 1974385) (lf 3178869))) (node (node (node (lf 7379454317793767399558) (lf 1144024264971190307) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1378133375436873762) (lf 17248583748) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 134705007206597) (lf 9445872513900345131228)) (node (node (lf 7674638256168252833928) (lf 8855401012569777553438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 945832893064839180) (lf 16711622839) (lf 16711622839)) (lf 1810525) (lf 3293463)) (node (node (lf 119859250970770) (lf 9150485876150976970798) (lf 119859250970770) (lf 119859250970770)) (node (lf 1564833) (lf 7748380190965030502422) (lf 1564833) (lf 1564833)) (lf 2023591) (lf 3211591)) (node (node (lf 101716168335497) (lf 9127075848) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906480269) (lf 130855037943876) (lf 15906480269) (lf 15906480269)) (lf 1675407239156768820) (lf 3375485))) (node (node (node (lf 112711552868493) (lf 1135043453861691427) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 16778535034) (lf 101716973740197) (lf 101716973740197)) (lf 119311441748119) (lf 9445881518900173848766)) (node (node (lf 30238650343447) (lf 7896107275837910876200) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845889723) (lf 747675606019375118) (lf 16845889723) (lf 16845889723)) (lf 14832738461) (lf 3473695)) (node (node (lf 8191210140627843072142) (lf 9371864822732938641460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178126521434181) (lf 91270471270436) (lf 178126521434181) (lf 178126521434181)) (lf 68726792478797) (lf 3391829)) (node (node (lf 130303739076749) (lf 1157559254048997388) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 135256305746036) (lf 5436465225) (lf 5436465225)) (lf 1684415537923154006) (lf 1134986279256350736))) (node (node (node (lf 43433863667727) (lf 9150548910053085855760) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 9126969352) (lf 30239992635415) (lf 30239992635415)) (lf 8120901717) (lf 3318163)) (node (node (lf 118208171532423) (lf 6715425585324827770924) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 8707809036785230168078) (lf 16980091061) (lf 16980091061)) (lf 14967070879) (lf 3375405)) (node (node (lf 99517413531813) (lf 9372080996614564446262) (lf 99517413531813) (lf 99517413531813)) (node (lf 729161) (lf 97867675353126) (lf 729161) (lf 729161)) (lf 138554371571884) (lf 3228003)) (node (node (lf 131403519221927) (lf 1157516373765963798) (lf 131403519221927) (lf 131403519221927)) (lf 16174948553) (lf 1153058410315055288) (lf 819741997224189982))))))
set_option maxRecDepth 524288 in
private def p25638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65464782a0825319b43348999056219ac4cd82ed0cde265c11081670cc21c9c19b89cf025e001c4c08129061a22f20a7c66d0cd2266424382b10cd6266c176866f132e0fbc1108167138a011c0bb86610a420d541a0825d0e321a1435486c30e4e02b408b833700da03740a7815f1179271664983530692079c4e249cf8a6214b40168392938b19a433689990cde265c2a189850a8a239c4e7887d192619ac4cd852906aa0d24490856713ba013c4e249cf8a620d541a98033017d27160a588ae8ef71dec29c497f8d9e1f0c361497d824e226a4bdc34f069225c62d9827683c70d4c1a481e292db05040e58567009e01ac4ee496b8cda19ac2e6495b86f6271248ac029000d2376008800691570d4c1a78c05038d087e337866d0cd225ec4be821f0a8625aa44bc52d06aa0d3c0918c9910f3030c003421f8a62087c00b85d38a5a0e4a265c0c1000d09be1b1844a843f09bc334866d12fa19bc4bd866b12fe14c42968353069e151446e821f13960e540e485670aca24544b6817f06c6256c2e985b7139d087e334866f12f619b44be854511ba19ac4bf821f006a00cc44b887902ca0fbc4b8896d09961594455804701621aa43428749075a0d645f848ab8cd219bc4bd866b12fe159413789dd00a222aa4b8c6690cde25ec336897d0a8a23740198879006a225c10f826f0a6214a465183c706c625c44ef8915009e22ae64b88aa93bf19a4337897b0cda25f42a288dd04de19ac1a9834903d627f40bf85d292e319ac334897f0cda25f44b885b504de19bc4bd8353069227744ef85670ba624540bf81ea994719a4337897b07de0594335897f008e02c435486850d9e1c0465188ab00c224542b382ef03a5328e335866912fe133c178814699430dd41af8c9f98221cf210fc21f04422374019887899370d8c2214a6d85da18b239cc6ed08831db439c426f8cd219b44be866f12f619ac298852d0a8625ac13785790b960d8c1c5426f888219a4336897d0cd625fc337897b0a8a23741a7857b04de327c4ad4441888219a4337897b0cda25f42a1896b0a8a237406582490cde19ac1a9834f0af605fc0e48a69805a001a220c6690cde25ec336897d0a8625ac3358ca10af615e4220836313fb19ac334897f0cda326c4be44418cd219bc4bd866d12fa151446e834f069211040bf82768d971a3436544418cd219b44be866b12fe256c2db8a6d0a5a14a42208a6912e210944fe4ca18cd219bc4bd866d12fa150c4b585310a5a0e2c337866b0af219a44bd866d12fa150c4b583630b95327e2db8a54993b0d74399c5390e661ee43bd4c9b92e216d452a4c998a5a0d541a781230016049a64bc52906aa0d240a54c9585c2031c1264c938cde19ac2bc4c918de21a463dc86908e7f1be439f8374991f0d4c1a08013001e081a646c0c9000d322e12c817c991319a42838534990f1314272877493df27bc3944c8587f228da3bac775029104be09780069907146462e87c70edd320611181e698ff12442224c7d87e613ec63b8535072e31ee248836c8b6319bc1ff85b098f319bc2d84c7789a2134c1b64c758e4e0cda639c5a10b1931c60bf81c898df11e43ba4c6d8d1a1de24f7c6870f651dd628c86cf0f861dc20a1c9ef02851d363e187008d171a2c3ba85188e0b132c2b581d5075a1c143bb874c98d70cdc62e87250f8f1f243e346bb8f761aea634c4970bfd319e16e8291048d319616e82910499318e11582fb02fe0782630c16d024a14b41ab471b8292097436887b50e3509be0bf82fb04dd317e17d822b06ad047e0b6811e946f0d8c1ca49ef8daa0cdc345872c93db27b44f78356944328dc519835693ef2884511835693e727cc4fb8356824b05b409246a78f561a9a326c66309e6193262ec6630c99316e3e186ce8f371f0c3cd47bd8f561ef23c7c5190eca1f243b746738f721e3a2b6c6730f1e15b262cc6f303191df63be853898af1bd435ec7950d7931560f989e89897312c1b94c538eda1d12341c6f9081e1a0c3ae4c518012025a4d4c66f0cda26a2627c6830df11cfe34187468cef19dc39f83768d4b1eec3524c4d831a312e3a2876d0ded19ee33d800292f319bc33685470a9225e24d4c5470a9226a2624c453188f0ddc622c40f18871cfc3dd875498831ccc33986718ce2000a611c17318451bbe34186ee987f0ee41b64c3d884630ee2068c3986c230de6088752986b0d3c1a48270980f000c603817c8d631ee43584c2b82e630aa619c00b000d30c6616840c8eb71db43ad47818a7210343c087598f2a1d62379c5390de61eec3be4c2f876e15e2616c75b0eda1c52615c1f3032130a60d3818e983305cc1408539183208fa613c0d113f908ee11d87110cee1bcc0c74c2584fe2852611c281047d30863c08538983f1c3c372c7b90dc9307612a823c9837095c29c823d18331e04389c7950e25305e0598009013125662ee8958982b19b433582670b99304e337866d0cd223ec4798585119d19e633c800298231ee43994bff97fe1bca33fc5390f0619f633f867d0005302e29c87830cfe19f46054c0f818630360078006981705cc0014c098006301e37287b90ce13016004800698070ddc600c73f17ff19dc33ac67500052ff63be8bfb8f761cfa3bfc77f0a712fe63dd86f297ef05cc5114bf582e606425f9c17504752fc6298852d0715) (q (ReplayFast.packedGroup 6 0x1b405d8881014e19bc334852d069e0cb410e80a311ee055c01a88c101ea0492053c6690cde19b44d8825b0906263423c89ab0a1e1b0c07c88a105621c9c36d866b13660bc40b180290cc2274c07a80f71182087c188833702ae087405388f7006a26e212dc6690cde19b44d886c301f22284158866b136616dc3d886610a5a0d541a785f31932048c0ea800683c700bc018871883ab19a4336866f136203c407789ab0bb6087a07cc2b102c6121c0668116805319ac334866f136619b44d8804711ce22840b28487056e096c4b081d512420754334866f01f2230401488e71142059409781e3000e260c3df8131061a1a3c4d786d909d6054a0f1c66b0cd219bc4d9866d1362096c4b085b705da00a4330812f000e260c09889af0986183431541d58cd619a4337866d04b600a447388a103aa001c06485cd03c50756337866911ce228407c88c101c226ac06e81d5005214b4290853f05de11aa12dc02904b61aac60a87b3000d1aae12d86690cde03e4460802911ce22843e280070186090c3558a108f8b096c334866f005219ac4d9866d136214b429485b5134e1114177c0cb000d096e1778c3503aa00a41a78341000e14fc12d80c105490bbe1778bf10dfd0c4e0b287c485df19a433781d5069e0d24136827102ee06ec0bf892d125e0bbc12dc6690cde03e446088e71142087c06f81d5005219b44d8866b0a5a148429f85cb0876119c4d5810d04b50bbe33586690cde26cc17780f91182075433689b111ce228415b8165008e19840c989570626083c19b89410e4d24be334866f0a6214b41ca871b13191b163da86c481f300a407c80fb818e001a07cc029069e0d0407d892f054a03e4003492f8a7e075207dc1d50a7e03ea0f1c66b0cd219bc4d9866d136214b4294834f069209c422281e281f7087c01480fb000d248645884cf019a22bc4bf81168e531ca419b40fb8cd219b433789b10a5a148449085db135603ec064846a924319a433788e7114214b429080c101922854235892083ab00a426580290cd219bc47388a1069e0d245038007125e07544a180c704e1250e337866d0cd619a42968521069e0d0460a82a10b96087c07189ab082611a20eac66f0cda19ac33489610b9a19ac334866f136619b44d885b703a924be334866f0052001c33589b30cda26c43d989610b6e24bc0eac0c703a924be01480070f6625aa490c0e313551ece1a78349018e09b2355c0df043d078e4d381e312c1174e4f783368053174c0148009002224ba014c6690cda19bc4d8853106aa0d4c05e802b00521c622e9c6690cde22042e9852100120d041aa800b02be230400688e711420d4c103895700e6278c4f08c55124214ec4f545d38ba60d4c1a7819b038d174e35586ff0a62174a355c6690cde220447b821d11ce228400c80050cda26c415b848702ca011c33589b30cc214b42908355069e0d04004800b001a01040af88c1128602c435586870d8a1ecc08c892101c2037c2ea89ab043e17cc23482a10b6a16dc4d389610822090409f49438a6214b41f4812907720e2a4a0c6850e020742497c5310a5a0d4c1a781c707261bfa490c66f0cd214b4290834f068211bc15389ab01c6087a473cc990996239238ec7c90e3923961aa834f0a5a048a3dbc45513551b263db87770d9122f64a0894d06de254a457c2f10291226e2db8a6c8e370e044ad41d594c628ac1a7834114220a840ea47198cde19a438c85430e351c6633786690e322632356c87d0edd1a2634486ac90fb1f2436c47c5823625fc0a447a98f761ea23cdc1bb030908ee0b9823a8e07027c011425d8cde19ac334825d0e0626ca38dc54911ed1c662a288e48e0715a4497425d8cde19a412e46ff8cde19b433489b111ee15244c646af94ca3094516425d8aca15ac496425b8bb628520f1c5b7184d075613f821e82a31a3435741298252054464981e282a304a464986690cda2664335899b0cde265c1a9834f1242150c2a2898511ce0724019887d12da22bc0338c96829f2ff429c41298cda19a44cc866f132e04a42a288e6825319a433689990cde265c0948543130904ae3cd87008253271402381770cd219ac4cd866f132e04ac00b803310fa059c11083ef01621aa434287010252257c0bf89210ace0bbc0ea41298cd204ac01a889b006621f433689990cd6266c2db81288257271464986690cda2664335899b0cde265c298852d0a520d541a9834f069204ac2d985b70b6a257c4c9817f1242159c4e58127088a09c44fd889b0196044c0338007141a003c05e412b938a011c0bb866d0cd22664335899b0a5a0d541a7812b10fa053c4578069099e0bc40bf895f05620544066897c82a3058c38d414f8a620d4c1aa80bd00da27140238177192619a4335899b0cde265c330852d069e016c490821b0ace0bbc4da89cb03aa1bfc381868f0d121b643e2812713f618b444d81130a1a28340a88159117904ae4e2809f025605fc033412b8cd214b41aa834f12be25f4094c66d0cd22664158866b13360bb433789970442059c0bb8661069e0d04243814f019a22bc09486850e321f0412d823702560cdc39486870f6617cc2ea89cf025e001c4c080c104720a9410f412b846e19a4335899b0cc2097445e812b025a26044ca82cf098618aa12ec669069e0d041868313062226044a1821f025e) (ReplayFast.packedGroup 6 0x1e1429c46c38a6214b460283928d5b05cc62c46ab87962942347c5f114a91a36337866906a60d042ce853d040d1a1e0b180cf0566046a342c22d0175198627e865e8c5b24d44ac89508c570a4c126831d02090e46201823501790e3e1c7852b072118361fc84d30a6916de0b680f502bd16d620080ba899f172426c8640898705ac0a5446b845a079a1d6c10f0212002c1618126872b032c20e40f781ee0af412d432d891614041f9853485db0d6c1f283ac85d3003c04a41578a321ab40ab426f82c60ba40a2425d88f6038408b425b891e048a0f5c00b10f102d600480b5038200ea0f1c73f031d07561dc806483a3033c2648312815b08841f780ac825313041d340f98eee1b5202ac68d0dc500a633786690a520d541a4802900aa052c45840a782c6029a076c47f02c60adc06780a7823625fc0a2405581da19bc33480f9135e12e402a812901ba19bc334852d0a420d541a78341000e00240af8469118226ac07080a68253037433786690a5a0d541a780c70266048c4608129114103b6337866901f226bc02a80dd06a60d3c1a4834118c2228407680c702662304094c0df0392087a076c66f0cd203b409489a681db19a4336866f13620d4c1a08349069e015406e8c6111420adc243853106aa00a405f88810cd626cc17884cf02c614b42da80cf01da051434286d10d861a1c08d8761003610c44c68359072904a6334866f06a60d041a4834f00aa037463088a10a620d5401480bf110203e44d784b9000e04a40e88019139e23da0e8c6690cde14c41a98355005202fc440852d1372014464289c4825319a4337835306820d241a780dd18c222842988355005202fc440852d0a42263400d89c908d21eda07cc05501ba19a4337852d0a420d541a080f909ce13ac27289a3118226ac0af8091191a11a207cc49f028219ac334866f136603e44c1813d0c1a031c09440f9893e03e40e880c70a42015406e834106aa050409c815f0742024400341d186920d0417141c9869e0d04150853f054904a633586690cde26cc17884cf0cda26c4330834f069212943b2868f0f7e18ac2d985b704e2258207cc49f0cd619a430e40a78246228202ac66b0cd219bc4d982f1099e19b44d88661069e0d2405386850f82015407c8559113618b44b8896081f300a44ec80f90cd219bc014834906a601540f5892d039a287207cc6690cde015405386850f8219ac4d982f1099e19b44d88661113618b44bd896080ab19ac33780550af219bc334866b136619b44d882f1014e1a143e084cf0cc201542ac862d0b6a269c2d981c90a5a14a41374055839203e405386850ebe19ac334866f1366133c014866d136214c42948353069201541e3835906c6269c2da847f0862033c450803503ce060a02ac12900520d4c1a4805503a2277202ac0290cde19a41a9834900aa07520e8c1e704b90726334866f03921bfc0e88961019a239c45041d583ce24b20e8c0f902ee029c34287010cd219bc0bf892d03a2002400380c1140d074633586690cde26cc17880290a620d541a980bb1102013c10c81d083930d4c1a78349068227ca07cc0a70d0a19ac334866f136619b44d881d50b6616dc4b080f9039200a4334866f0a620d4c1aa80bf110219ac4d984cf02c6029c34286cf03aa16cc33689b10b6e258407c88af00a2271407689a70a5a28da07cc66f0cd203b44d3853106a60d5401480bf11021d2433589b3099e14b4294834f01f2049c22588a106b20d8c094805107d2078c1d641d58cde19a4053868501da269c298835306aa00a405f88810f821b3c33589b305e2133c330852d069e18b42ac81d5024e2284066896101f20e541b1812900a2078e12e89b902fe006447b40f98cd219bc1aa834f0a5a049c45080cd12c214c41a98029017e22044c686ff01f205fc027892c83ab19a4337853106a60d5401480bf110219ac4d984cf02c614a44578051138a0f1c1b181c9931a19a4337853106a60d5401480bf110214b41a781271376006c45040ed8cd219bc298835306aa00a405f88810f821d7c367866b13660bc426781630cda26c433085290b6a11fc316855901da22bc218805106b20f1c4e240ed8cde19a42968355069e033c07640f98cd219bc298835306aa00a405f88810a5a0d3c4dc801b01db049c45040a78cd619a433789b305e2058c014866d136214c4296835506a61b0c053896101da228424382b70232045c00b80cf017e269c4408019003623dc4c680f902ee05fc496804f072a08641ac836302520fa438240f986a60d3c0e440ed8a5a0d541a78123005219a4336866f136214c41aa835301da22040f180be81db19a4336866f136203e44d581d5056a03b447b41d58cd219bc053896101f226ac3d88c99069e19a4336866f136211e43308349000e225c0ea82710b6617ca076c355069e14b40938c990cd219b433789b108f21dc433589b3099e058c3308035131a0fb428c84f1118203b400340f98cd219bc393866b13660bc40b1866d1362198407a80f71182087c1568311066e19a433780a712c219b44d8852d06aa0d3c09380f903c6220207cc0290cde19a410e821911ee318c49640a78e4e1b6c361866b0cd219bc4d982f102c600a433689b10cc214c41aa8353056203e4450825b0a1e11e424189ab131a239407a80f71182087c188833702ae))) (q (ReplayFast.packedGroup 6 0xfe6008372805b11641bb4029807e05fc014819b191900a6016802900da14c4290835306920d0410386c305c6017407f81c907b21d7c355866b0cd224dc4a6894b126218243cc8a2e81ff01740bf852d0a4214ec23780c90f7d017636a803e805b00fc0bf80cb005a066c003402d805a0174014802d0ebe1484298806d07b20d041a9820d02fe032c01f834f0e7e1bfa016c17f019600fc014806d0a5a14a42908353069e14f429d86f9038a071c2378c15083a1064003802d08960da41cb868c807f00fc2908531005201b429e83d90e4e05fa02ec6ab005100fe0bf802900da14c4290803f07b21c9a01fc03f0a76296a01fc14b0baa0d041a7810305460d4c014806d040e05fc29685210d5e1b0c3df84b908de0e7c09f813d0d0603fc2db805d0e0217ac3c286e3007e29842ec89bd0702181a0a5c0c902fd040e361817f0196175429685210f7e11bc530814b0206001a0a5c17f019614842ea852d0f7e11bc341870109721e142ec860702fe12e41cf80cb0f7e0d54294834903d6001c38d80ff0772052c09c46078cda19ac4c7860713151ec600680068f5b17c42f0472789720e82371c66f0cda19ac3c2818b0502176447c88f31142181c533468f86ee18b62f08743043f1e543d641e1902e151c41e417d82e205f20bfc17f0a7e07841a9817f0a7a0d04014806d041614b4290853f08ce14c41ec86ab0a7e14f4337866d0cd226744d0899f0dc629bc2ec854512de0664474417f805205fc29d875f00da0d041a9820d043e1a3c06086830df217ae33687b082ff087c014806d0a5a14841a9834f0682119c151817f041a1d7c3168a5a82ff05fc0f0c87714b505fe10f802900da0d4c1a08207069e0a8c296852108ce17ac0f081c702fe1b5606086f882ff0d041a782a300da19bc33683550a4205fc0af897312ea1b542a1803312c907861a0834f05460784393817f01821a0a393c66f0cda1c9a357c66b0cd20d241a086af05c51be61a9834f1866071a341c5310a5a30cc1c945eb8cde19a4316859d145a0f24457421f805214b4290821f0a762fdc3af86f9089a11a42f587b30d060f2c51446838a4214c4014806d07b20e8424f8029079629ac341818d035207ac4e647b380521d7c036834106a60834290853107b219bc33689471292151446346f98052087c29d875f00da0d041a9820d0a4214c41ec866d0cd20d542f682790536057c3d986f90f8219bc33689471292150c3e247c187961f023d9c06d0cde19b41aa853106a625144a78951116e01d443a87b30a8602f4019893a843f087c52d47b18f6222044678543118922be0b9866f0cda253c4a883770a8a3132450c8f10a8623823afca2303e6294210fc52d0a42119c10f875f0bd6078443bc453148917ae1a9834f03d6071a0f0c66d03c222ba10fc52d0a42119c1a78341054e087c33688b1182a17ac43b88a114a917ae2968529088a19b41a9834f06920d045138a2b0bd627b2458c3530cde19b41a781c511621c9a02ec3550a620d4c02e80ba9163288c43bc285140d1b5643b80731171078633681e113521b5211fc175047d22be0f089890a8a237a455c553184122862f8897491370ddc2c688978f261d023e2cc4b17e91f065358455141d1e4e3d587928f6f2fe439a468f8cda19a429685210d1d1ec6337866d0f811e66533827f142d1c6600787b68dc719bc33486e3128900a601486c38cd219ac357c4bd0c391a3e0e484690bd917ae21385f11349087e229845914150786337871883230a5c087417f8f6227fc3578283144900a610f89e914c229442ab866d0cd20d4c1a78349068200a429f8bf7041227dc0bf81e10bda09e414d8a070bd6291422a80c70cde1b0c45581910e02161438c45eb81961efa0f0c53f0aae19b42968521089a17ac60780c708d21b0c45584b90e021e141d083c906ee1d043d5879303c21f14440858c83c319bc335818b0b0a23d430388ee82ff00a4336866902fe17b438281c882ff05fc060852d0a420324234417f8bd60d4c1a4834f0682288429f89f70d8622ac3c2827f0e0a281a014ca5114c219bc336866b0cd214c429683530692296c32380290b42292c2bc857b076e0efc51f838b03c20dec380817f13221734347474598a60dda38cc8eb1352261a380c66d0cd200a438c87010a8e26420c8c7b30cde19a437c819107920dbc45e858312791be64ff8455144d06460c886f70df21db439187450f320dcc2c685430a8e304a3d9c66f0cda1eca440c5450a8e24fa3e2c66b0cd2234c468860711951f064aa88cd0a9224f23dfc4b908391ede0608159021d1ece4a888c90a8a253a39fca69038d087e29e853b13d21cfc10f47858cde19b43c2897912ce15144b447b18d5e0a041428a088f0b19bc33688d911b6150c46a475f8a6214b40f583928e931bcc0c7421f94b60d4c1a0834f0692087a39fc0c71156303452d835306820d3c1a489f70cde19b42968521140e11bc153828508b21c9e4b988d70a8a25d210fc9f714c20b8c51082a30502087c382c00f0995087e10f8a5b0cd614b42908a0708de11644b1860912ed1c0633686690e3223ea2c7c6470b1d18b633686690c591bfe337866d1292251c2a189388dc726842c2899c8c5b18b437185d90bae24ca371c6690cda18b410f85db12a51b66007815901391b562a188ec8d9f) (q (ReplayFast.packedGroup 6 0x5cc13f8962939312342ff49c5818a119420c40f381e6048a2f4c503064a17a42c749bd876e0e724ddc3030aee14a24dcc235017d26d62458499021526ce24d8122821b126c30041098212001408649b1896e0e7a4d7c4d309ae106a499c06900ca08b405e4029805224ca16cc02905b11836014860c865b00a41964701805231f229ac0290e010d5e014853484eb00a41ab427384ea0d0c139437188a60dc24d5c00d12f606ec02f803a9353127c1e483a0934f0e8c4d2c3c90739268e021867c934311043d2499f8b8610344cec75b0f49266e3b2840c8e730d7c39c817a9273153c49c85709333068c0c247338e660d82452c77d0d022202445c8a501be222a451c8a301c222124cbc0b3007126560a380ad0d121b4a399c1710e651d260b98748932706a40c641e382e6116414281e293230de41b9498f8d4a02124c6c42306bd262e610871317e5259e40b8966930f0024646498589720e7a4c1c3b90739260600681bb007925fe0a980550a3122f645e857292fb064c0c1497b8376060a4bcc25902f525de618823c92eb09e4127824891eb068c47a49718f220dda2efc5f10bbd25be629837292db07cc0c640f181e2096a45dc1750a71225644a80e111751dc602187708e97010c3a5496b82f225a63738bf9031d259e3be89658d0215424b1cbff031d258634d874692bf031c171495b877e0e724acc37b116d255e64f8372916f0dcc45b873c92ab0dec64e42bf857e17fa4a9c30103cd254601a82c7024d253e2d088bd0ae112ee25d80c90835253611380be9297114c1bb494980ba2fca4a3c2b9054905760ae82030139251624781269287115c20549418502063a49fc285031d24f6226893b883e106249cc1cb0f3d24de1a2834b04e124d611581e6847f0a0c11f493385f6088c1ab49318be21542497c4230b8524b61408bf28b7f17c42df492191ca08cc1b488fb87f631e247cc423162d1dd6131877491ef125409148f5849e0612479c28111df063c0d188ee91e3087c37a48ef915e06123c7c78f094523b613c818e91d7114c1ba48e98582071a473c267049123962d8823311c308bc0c148db84d2061246cc3fd0c89235e226837691ab0de41b548d381960932468cc0902f1233e2818606919b188430f83250cb1232e311861d05f21822464c0cb0495231e20a844d0edd23161bd835c918306a40c748bd8ce61dea45cc43b06d922de608835c916331041ae48af849e2fca450cc5306e922062d0854e90ef109c2054875856e0d223e4c1a502f11c8639087ae829f053c1ba47c5893e103a3e1c25517e51f061bc87bf883e0daa3ddc5e10a92063a3dcc3750f6b0de43c2836a8f671cb432547ab87020dd23d1c41f06d91e7e0d181828f3b17c42e047998e4214e23cac3750f23310c20547898cfa1e1e38a8bf285d305641744785883e102a3bac2d704950b6616c87748f0709a40dc81848ef32fcc068840a8eef095c5f9477585be0d5a3b9c32302bd1dc605080588edf0dac1bc83748edb044c06a476986fa0dd23b3c1af02f11d963ad86ec8ec70c0c3044761884e095c3afc40b185a2fca3a5c0a10cf21a0c02c473f983e05f2398c0c3052e0932397c2f503cd1cb634587cc8e5717c421385c08e4b0b84391c0c704951c863ad840a8e3f0de41d183688e372fec1ba471781860932386c1630ee9050e0b181428e13058c643470782ea306a0e8c48103a103b626480ec8d0f1204343462b818618aa12ec16504b90bb626382ec8e030b0462f414782c6051a0a2c163028905260b181488c93198c324464b8cc6192a2f9c6650be505e60b8817882f705c40bd40b182ce02c208dc1650235045e0b281168233059408c45a58cce169237fc7310e411bf6398870c8df31cc438346d78e621b5a371c7770ed11b863bb86e080071c8c00146d58e461c5a360c7230d811ae639186b88d371c8c34d46bf8eda1afa35bc76d0d6d1a8e3b686a28d331db434c40458f3a0112361c79d0e951ad63da87628d5f1ed43b046ab8f6a1c7a350c7c30ecd1a763e487648d271e543d1468d8f2a1ad2342c7ab0f211a0e3d586a08d031eec3c4466f8f761a4a336c7b90f3d19ae3dc87868a731e0c29c45198ef21462334c7730a3119863b885188cbf1dbc28c43378e5a0cda32ec72b066d011634e804480071a04001415382c2054a0aac16102a902be0b380ae8cb705d460e423d82ea08f20c7c173031d06360b9818c838b155c0e245b78a0a16da32cc6690cc1133e33584ce8caf19b4634464582de1a122dac16f0b69096e0b6825a8c870bd464040ad82ce02b2137c4c504dd19060b88c8a8c7f124464240bf82de02fa05cc16f017102de0b780b6817b05bc05e40bb82de02ea0afc16902bd16be33785ae8b5b19bc2d645ab8cde16aa2d4c66f0b51049e0b68126824305b4090412382da048a304c66b0c89180633686008c0f19a432f45ff8cda17fa2fec66d0bf917ee33685fa8bf319b42fc45eb8cd219722c7c6690cb514c633486588a5b19a432b45298cd6190a290c66b0c810e46335863e86ab05bc1c840f782da03da1a9c7b50df90d3e312862086930cdc28c8c6d0e5d0d0639283368547056404b420d82e630a20e4c0b3012907162a98bd68337155c2c741918f921c220bfcbfb0dcd052e0b981e282070f2c62440ff8026064202ecbfb0e21) (ReplayFast.packedGroup 6 0x5d402d837907020dec5488bad13560da202dca37141e027c0ba8aed17660f2c00083730e7a1d04348866b0ce61a9c04281f103ea016c0ef897b03062a440d1802280b705d45d88a37176628d4518817102e614dc2d088811272152c0d183a3056a060c0e581d700b615bc2d587f910760bc4200872912660d4c00b81b481df0fdc27d83d8810f05d45078a37010e2a440dd818302ea2bb45d983cb141e021c548800d146e03bc0dd803b06f20dcc3a087930a6e077c0eb8bb10b56211c2d08c730fb60fcc0f683d90a122012043ca3701de05d45768bb30796283c000828d03da0e041b9858d0e7a1d040028013032a1ac43538b47010e05340c1818503ae093c105831b026e05043b68b1a8b1b07b40ba8aed17660f2c51b80010a6e0dcc39e87410d221a9c3c980870b1a1f640ef85a117611f6651b8a0f12fa28dc0c1814d02ea068c01281110fb2292c5a347d981820412146c01701de05d45768bb3079628dc1c083730e7a19ac3ec8841168e0a340d188810a9e2ec42cf81df077e15f2146ca37141e05d40d08183051a0a740ed81d7144121060ba838106e61cf43358a371766283c4208bb10b4222040d181a1030614fc13c81d7176e28442d580190fb5210639e8691146e05d40ef884103051f660ba8aed01de28dc5d983cb14aa20e41c78847078a1f62423c17517662ec44ee884694ab05d45768a5501dd296e1fa85a894ab05d45d983cb0a6e0dcc3a08793146e29445d885a10b161cf4335854b0ce6283c3f589390a7e067c1d187df176e0e3c5134a51877e1f660ef806681df05d45768bb307962b3c52880ef152202843ec83f307b214741c940ef946e283c0ba8aed159e294400681bb006e04445d983cb06f20dcc3a087930e7a19b40c2897b0ffa0b0c52a81a10a7e09e45db8a11168e03bc0034a1188b2284252ac24f02ea1fac50781ed190200a418d83290a7e2edc0cd8bb90c3e18bc31285bf176929465078a3702ea2944548800d037600ea528c0a107021f5a38ec00d0e3a282e16181848e3b00dc2da89808df70a1c38e86fa908f168442348b7801a00da412c37d116d1fc60508a0b0fb61fc440a47d38702044c3f447d181421f443eb801d0fa5201641280731009283e0ba817316fd212e113808f0175208e1bd883e8b0f161c41188250b12211a411c5850b06208a414c4fd0c36163a2c3c84b10ba161c414499d892e124c1b5481d89f20d5c245848906d5206e196850106d612241ab47df86da0e7c1b4849109f613441f983568fab13e4507479f8b4215c22d8c6270b85159e26f84c289b7136c26143c3830e0b040c140b7933a1e7202cc1c30309013e1a28a3702ea05cc5bf87fd15221e7c5768a511762013c0e5830303b62b3c05b80a10fbe0f0c42287d70002068c02c85b10aca1f6a1e1c175146e05cc5bf87fd14a9013e0ba8a3702e62dfc3fe8a91070205d451b817316fe1ff43cf8a511762296c17e82ff068a013c42281a30786027c03143c382ea2a44011866f0d321cd43c5854f0b3e207440d835d175a0f0c05e87d50ace1f7a027c17517622bb45488acf016e028402787d50fae159c2d887da94b7061c51b4a51946e077442d8a3703ba0d142bd857f07f616bc40fc17502e614f45bf479f82ea28dc0b98b7f0ffa14f43cf881f176128fe1ff85ae903f28dc0ee8345147e27823fec1bb10891e7e0ba817316fe14f45d9879f146e2a4442281a314b622043c586990046027c0ba817316fe00441e481970131013e40f87fd009e1f7a3cfca37108a296c0ba879f14a22ec252dc17502e62dfc51b81bb14ab0e045484a5186e605d40b98b7f03461cf433588810a7a2eca525c113163521160c182fb03091e7e3cf8a3703ba21140c082ff0af52116422817502e6065c5bf4a45946e07742bd8a3f946e077442dc2ff030d21163cf8175146e05cc5bf81dd12f62a441c083730e7a1a4433588450342068c29f85510af62edc31c85f1176921160ba8a3703ba05cc5bf897b1522004c0c18b471083068c5118b1a8f3f05d451b817316fe07744bd8a910b3e0e041b9873d0cd61e7c2a7481b903a210440d85671089207640e85690aca207a40ec81d0ad6216a51bc17102ea2d92517c48d0c0128b634d873a94570df41ae4a29906a21542ee8860944f17644164833906621742ec8858944b00340df81a09447044c0124a1d8be2278c2a849518932254250dc22d04e9285e1bd835e942b0c0c13a4a1186ee1b040744a0f89161832506c8190a8a21823f8c0190fe1282e3e985450fb9282615d8a0682030c8c080850502bd281e11582f504e927f6216835e93e71ae43ae47eb82ea28cc063816f02d6281c4eb8065000e0d440b9833f069a0d1c4fb8171143627f44e089f302de05a40b5816d0022004c4f38a0302261f443f180750fd60e5c09c4a0786a205cc19f834d068e27dc0b88a1b13fa27044f9816f02da001c008801313ce27fc50149fd82de05b400689fc93ff044c05087d093fb06ec01b49fb8eba102a4f7c455188d27b6171813693d70bfc2ba84cf06d9165e1fa8597045216ba4f4c37b0a9e0dcc4f1cc530f1527862bf857b07f616ba4efc5370ce927761ff85a893b303ac1bb86c18d821d1a4e9c00b0995273e244869f8a020d5a02cc059004619bc34f49cd97f22fec1ba85db031d272e133824692c7)))) (q (q (ReplayFast.packedGroup 6 0x108c20587550ea62fec6088361134e0dda43ac16510e922960ba898a8adf154c2b742198aa62292029c21900a522fe1ef88be8e3b06ec38e47df8fbe0e72525c171115528860b8867c94130fc4510432585760c922d1c3b70b45277e02189de82530f7409445a587de1692146c487051903ce15e80f2917b030c504461b863e186a180c3011179171e24985c6903f0cac40f410d85920432524c0cb083126ce16489b290530c7c41449bb89ba26ea4e6c9cd0aa12916211879191d6114c3c84a37870a0d7a51ac30309b214a2510c3f306d1284e21d836a9423030c1244a0f884e1e02505c45906e9282614d824893d7135429049e7858609c24eec2330b25275e0ef8182840f08941908193040d273e1d7836907e60e7230dc61b09fa17aa029c05303a525f6308897c938317ac29d858e937317542ff49b78a7616ba4d5c5e50b1d25f6187864892e719b42e1496787ae0e822d2c2210b4921d624388748bc7191c2f1494f877e0e7a48bc01b122d1ad622989708ce715543394471949e1684524445b8cd21ad422d42d785ae11c417f82469273114c43b48e190f61d1c1b942d5818e0b54125414f86f6053a46fc2c3092a049a45fc47709da146245ec0610acd171e16285c70c0122b611680be913b10f421f835691330edc1cf487b82e6000a425c1710c82096429c85618ac2170a423c39f07e20e82420c62f0c4120ee2db848f01ea0cec09148398d021b9a2c9c59307ea16ba416c57d13d615fa40fc50b0b1d2076269836b07f22072406c3b9073520161cb87de8faf0c640c38a0903091bee1f889af083a273c20d46ab884a103233bc5530ef5168e4de84fb073d15be3bf879318e514ce33b8754813707340bc400180020e5c04d87610e0a00041e486ab093e311c22a8a02813705bc0b58064800314bc35584050002148c0b78169012e003c23483510df60d3400881c70a660e4c0b5809b0ade07542d1853b0fad168e1a6834706a20cfc4e089f71476168c402456f8a5e10142918469140611542b78381138115be0b7816b02da21ec44c88ad11be01242b748058352237a3fcc267030900061ce83a302de05ac000876103aa256c51d8a49097a297c2aa89548fb7154c4a7409b82de05a41a8833f0136025c00882088fb305a40b68973117e037c44e47618ec2275a3ebc45308aa284a3b0c04313cd1c2e22a827f0ec11bee0b7816918a11aae25c8a428ce7189c45e45a386fa270218bc4f7062e05522c6c30b066d15be0b7816d0346006402089b6899f1cdc1af447185ae187a236c3f710950d4e1c285f106be016c2a841e9806e00f4200864483cb07941a281e8864b0ae40c2431587960c461bd8372860f11c428e846c85e3122c23342a9857608940c981c6851b0adc2f942878016043a0fbc3b906d107d60ee81d904e9076e0eb81db04e9072620581b5986e0d7a0d8c2ff099d016e220878a809f283c51b805b0022013c0dd81b10a7a23840d9ca3f0b5e100c01d41b182ea28dc507804f0376016c00881b10366080c0d0853d0a7e09e4192829d06322ecc5db8587168e0f2422c802d0d1e1d0c2f8821f176a178c3238bb90c5e187a0d9c1b1146e013c507897b03b206ec0c287fd02ea005c02d801102e205cc29b858d1442289429e82a90f060b0c1628bb30a7e2ed401b8981176e17c4045837910b2259c41a87f3100e168c0da831101be1bea0d8ca37141e013c0dd805b002206cc0d8833d069607f40d0853f0e0a0a920d8ca37141e013c0dd805b002206c410181830342079c19181c8836728dc50787fd009d06c651b8a0f009e06ec02d801102ea28844bd81e70166282c01b404f82ea2a441c081b1103e283c02d80110366013c4ad839d076216bc4dc82290131013e0ba8a91070206c440f8bb3141e016c0fa805b141e28dc3f5820303fa013c0fb884504e907de507805b0406013c0fe81b302ea2a441c081b112b626f41ce838f076220ec40680bf0a8a1f5c41e801905921fa20d9c17515220e040d8881f1766283c02d8a3703660e3c4ee81f50406013c422818313063202027ca0f06a6064c02741f58022161c04e832b0a1607d20d9c175103e2ecc5d885a115220e040d88a0f00b6004441d85ab045208d404c41b182ea0a1c5d883c9103e2ecc548805b06e61cf43a086b10cd619cc3c98a0f00da05d451a8a31146e05cc29b88810b4231cc0d181b30362162c2a583150bde14fc0fb8bb7032217c41a08bb5030606140e5824f0ade2c6c31282f10b96107c06d4287903e283c51b828707ea16bc0db88e0850f05d4548838107920dcc39e8a450d221db41468175103e2ecc548805b00da283c0b9838f107620f42d18545101a00941a982b7060e080c410858503ee20fc385832506561aac416880101be0a1a146c17507920dcc39e866b146e207c5d98a0f00b600443f585ef071e15442a581a3030606140ec82c504ea080c41081a10b0a0a3441f476d876e0da41b683f309220e4a394c0290305163651b817506a6060c0c281d9057228821a9ca0f146e05d40db81b914410a36283832503eb14fc30341f187ae0e7202dca0f0a7a016a0cac6910045021e22a840a80b705d45768a0f146e2ecc1e5808700b606540f8864512f602e20f8c40107ee20e20cac379141e28dc0ba838106f62a445d6897b11b20da202dca0f146e) (q (ReplayFast.packedGroup 6 0x30c07f48f991f22e4c5ca8427162523e66c588f91629362e21684251739362614582c30209361e63c859c9b0b00440d04d8380260a5c0d04d81846a02ea401c7ef1062037c4014d7f800a099c6bec2490faf1f5c1254d7b97e61c445fd8a0a9af317442e58497058a17fa499c06507ee02244994d778afa15e4290c30309b21482399c733073d1a7e244869e807f0e0401f44d189a2122427c83569adf35bc1b54d75908e32241d04d7384a62c426b8c7d5076a0cb41d04d6f86da1f5420d4d6d971210b45884d6b977e07cc5c04d6980862bb26aecd5d1575359e31389728123024409f4d6587ae29526b1c043158935861be8c4499fb05c467e471d86961c7240ec81d06d9212e3d2884a9abf010c57b4d5d80862b8211dc1870476060a30ec62f0c39356e0d3896a9ab3154c579478982ea1e22680c75d0e7634026abc62f0afd31ce6a58c72934b314c4d24c7398c633d244bcc73112e0dca35ac6ab0792109435a4d55822204226a9c3c912e135463a187470e26306662788f284730a040ba8c19114a1df45fc82389847114c6114d4f9646154c5904d1d8c4a34726a6c75d0e76108c6804d1d839615fa611cc2308161d543ae8bf90daa08e449648ef84fe23ba616c163185908e612782391a3930b60b280d69847114c6168c229a971aac1e4842514d535262aa8b209a8f0de46364d4588a6102a6a1c49f129d350629d8b269a7f168442948f188ae23c2628c94f077e077c6284d3d82e62cf211dc24f034608ea69dc0c116a534e619586069a57155c6954d218c5e348442046ab884a0e741d083a3093e1aaa69bc62f0ba130e60218ac28d5730e43554d3581822d32699c11301d134c65c68557170d34be2ab8a9e93e727cc2054d2d979e155c5e44cc9849e33242e745f3888228da2b8c57102f1174e2e985f2966303245984d2b9842087c2f14d2981822ce2693ca150b9934960608b4e9a4715545ee4a2d870a06a451b8a2d144528d62e78a350b9916c612b85b09a3b26640c746f382ea1bcc68e4d218c3a0c7c3034d1f84d6061a68ec27f114a23d40c7470f8e1e346e336879c9677031c59d4d19969e03145e4478984fe1e2268bc2f304e1345612b88a49a27154c6394d1182260362687c385144510a60d78cd287070e0c214835e9a1b12f44a74d0b82e219fa684c4bd073d341e37b818e9a0b05c45854d0388ae0a0c390c7210f5934061b08a4f081933fe14185e299fb07343a54cfb8702044c0d4802499f3109c20648d1834e23425abc0c701822d5a67bc53b16a533d60608b0499e72d240628bba81ab058c0b280d499e303245e34c01980231b2677cc5318d933b6211842d163d258e0d189628c5b18b45054b598182031c5ac48d78792235a378ccbf034e1bc43728cd299d7032458f4ce9876a232a673c0c701822d1a621cc6d1886021a672c6b10e1d338e1178c7899c3109c04348c5874a231266fc423142d33765c281cd158d318e22a837b18c626a462240838d4a020a66dc0c7175d265e2488495132d25a64b48cd299b31bdc5fa4cd78aa619fa66ac4bd0741334e129817a99a30e8c65749a5874626941b94ccf86f61d1c39d8ccd86e6269c4624ccb896e32c61d18cb0999317bc2a8434f869e170a663c1a702f532ce6598bbc8dd3107c3744bf797ee1bda65fc1a7197d2fc63888bf10e2933161e48c9699870f242994cc18346250265fc27f031d32f6127817a99771d1c3ae8a6e99730a040a54c4588aa31146364cb79762154c5d94561884609542b0495792ae28aa59dc0c1167532d609a809c9967154c5df46e993220d9a2b8c6e90ae132c61d08caf87922562656c9f301b5306e5108c1a8ecb1d944bc4cab86fa27f2654c6ef12f115762ae854e98fb0df42128c7c994f0df41b94ca598c200da651c553178d32761be8a689933044c1c28a37145a009264bc45506ed324e5a78553169914ce22a8533010d323e21184251649322e1e48a68990f1094642c37b18fb0d7c64f8c6d88aa0dd2634c42515c12fc65fd8bf098c7311c1bb849f0e7a0e7c60883a31189318608f8123093200ea4d0c9a10b81317e1628600824b0b0c24781248e730e140d7873898b31a6437641b5810e0df40da492f82fa15cc374c6850dd115ae0bf83728ac315ac4978560985b30b42054c5586fa1ce2628c13100d131363a38374877b0c6413a43b387660ef234fc3a1108e1a7a620c51b0a3a112a61dc5270a56112a61bc00d19190af615e812298631064618841c986b0c9c0af4c3189a2112a614c4d50721309e06582990491309614b8a10983f032c1244c1d88a61e6260dc6ed02f5305626884d7073d304e0d388f08bf3124c2fc48f1850a063c47887ac9813127c1cf4bff8d221cf41ba4bfd92b6253c1e4849f188d2fde6298bf18eb629be1bb87c587921f141d04a6d86f60d7c64f88ea94d70dec534c95706bd299e0f6818c94cb0dec52247b7896e26c4399c6fb07411126372870f0cb5111e2248525088d158e3db835e8abf09542b5855f0ac30d8439d87370dde1a4c2b0817c8abf158c2af817d14ca170a2b5c17118421b3c39986930dde170c2b5817c925f158c2af817d125e299634986ea94c7069c1bd8738877b0ef41ab4a6195f615545794a5f896e26c44a783bd119529561ce83a10746127c61d4a4f893e0e8c1cf498b88aa) (ReplayFast.packedGroup 6 0x309c2e38267145e292206fc0f1099e013c06580df0a7e07f62ff89c90926106206fc0df01e1067e006838e833b218441f85430a922174119881881bf05c4027853f0a7a2dc45b680df1192307c6128279033a067c59c845903fa2b9416b83c9196a0e8216bc04f183e09e40b8868f0be22dbc2e7841f087629ac5b341fd88b2013c0b883cb06ee1d0c10f85e30e4a2dca06fc1710a7a2db429f8b71009e07f459c845901be0b5c006819f00222a0c4698ae507020f2c1ba87410f260c8422f85350c8e32545b945358a6e28342c5432185b6013a16bc0df009e0b5c1488d910636234a16bc17101be14fc5b881fd16721164127853d16da133c02787eb08be0c845b785f110c2191c5b98535033a066c16b82748a6b068441382790b121a3a190c04f0a7e14f422f832102e2037c5b881fd167211641278b6d099e1fac13282750336068413c89470a6a2dcc32385e310c21ebc2a488a08a6b12dc311445f8c0e19642818394864305c406f853f16e207f459c8459049e14f4267804f01961fac40b88130be22dbc132832104ea066c0d0880b128e117c467881888bf05c45b68b710c8e16142c48b73102a203c466862f14b50c861908d9081bf05c40fe8b390a7a2db429f8b71099e03dc02780cb0fd6068c0cc88d305e6117c54181bd04ea319418f831d16e61ffc32387f701be20da22fc45907020dd439e8691144634120fec24f02e214f45b6853f16e2133c07b804f01961fac14b80130c56041408588d30a0a34e4226845f05e609d40cd8d830a6a08cc41985870b422dac2be89af07e20d5a0cdc1710a7a2db429f8b7103da088c11481fd03360f2c57244cf809e0cec1a58289183e0b042678d891b0614f40ac820a899f013c12f817104c22dbc162834b099e14fc09781710a7e14f42378b7116da147c28085030be216bc42488610b062162267c171009e097c1308b6f05820b14144834b067614ac28e853f0a7a04bc5b886070b5e122c2f881e110650afe29f8b7081ef013c07b82890586307a07bc04f019607fc093804f019607fc091829711a60afc23284cf1b1e20a461282f301ee1fac0b881bb037a00d45b8827518ca2dcc29e8d6f16da2d9c3238822899f013c06581ff0246309414b88d305e6093c07b811102e2107c46f81bb04ee341421d80d916ce1a341bd84ce857f013c06581ff0246309414b88d305e603dc3f5841901fe237c18e81bd04e907fe2478495083104be0b88b7116722dbc22c81258be2215207bc04f024a0a5c47b80f71491049602780cb0fd605c460f88d3049e0bcc0928275025e07b401481ff045207f429f82bf12f62b945b68b710796066c2268459072a2ce409a8286833705c429b889b06ee168439e874116d619b43c9857b033618945b985bf0c5e2dba15fc04f11be2514524412f9b060684006811e824b234c60f80cb063636446c1800d024a237c20c40f1809e1fac0b8817317062da4097825f04ce098c5e582bf001a06ec29f85fb179a17c43f287f512f60684014831b065209340788a288feb013c3f58291052e09d46878c608fcb06ec006804f04c6097c3f580370fca0a4468782748fcb013c133800d0a7e097c2fd81bb0fd625ec0d08029065218ac4038a28857f2a54027817116d204bc58f82bf1696044c12f811f04ce05cc5c1853f1a4d0afe027817116d204bc12f817317061fac14b80c3057e360c126831b0e510afe02780c302e62e0c009829702e22da4097826304be1fac0db82750c560934093831d091e043a097c17116d205cc5c1804f057e06e40dd8c2516962c7c0978a95023e044c3f247e181be1ffa097c12f049e05c45b481731706013c58f87f5037206ec54a8c991696047c08981871a4e0a643f04d2797962f342fd85f10fe532660b98b83049e1fee612804e8feb093c15fc171030a2da2097c17116d205cc5c1824f0f362a540278c2516962c7c08987eb025e06143c18187034606dc08f87ed19322eec21e87e105220a6415f8d268fc3013c61287eb048e1f9c503831d0e471f8c07285bb900e1fba270c04f0fd635f2097c24f02e62e0c0278b1f025e3094270412f963e16ec06880d3049e05c45b481731706013c3f58bcb1afe309409787e08b77093c391804e89c3034406987e10ff626cc20f85b30b7610b427087f48ff7107c1278d9f0b6616e42dd842d10be13865dd84e1060a0db430483c509851f8620f824f0fc226cc3fd85b91b3f173c5e54d9d86da0e2a6cdc3f3065a31dc1c54d99891213641ab432186420c6c19d8339049a09b2635c4f30cc608842c18c6a9b2f0da42234d95801e042a4a3c241128d1d461b484428983130433086a109491bf637e87509b03092c15041318262001a6a3c4031b01341e4d18d068faf099c3eb49538456254a687c22d03051be66a3836a898f0bf426143a993a62802175c2fd09b5086e3588c2c809b069c1bd895913d2343c1b98a690e7a131c372817b05d6238402683e704360ea43a786f903a5343e4ac856913d132e60d4838103c50ef615c83bc8f771ea45fc8bfb08a60a043dd88ea992323040d48c911a1d20262298cb8900f14fc1834105802604123ffc7ff100e17644044d93883a118c23082a69b230a440d04d8f8196106a34fcc150d3d363614388df0211362614480c3002636245084d8b9452175c2ed883681ff))) (q (q (ReplayFast.packedGroup 6 0x6e412f818483c3107c11a804f03c20a242488489092a14fc4c0822d024b010414b81fd06560a640928b508533010422b8802852f01045a98a9d0702310a144c1e10082101420f8235009e111428d852709ae365c1bc8393001a06ec29f81a108ce0ca419380ff03fa310c5a9422d8026030c08541e1846a013c3f581e1033e091a0f0c041080a08d402787eb04c609d40db81830052076c116822f0a7e360c0d08d8511ee00340f08c7f092209062938392846b01040278279052e0a6411a8b5304822d4422983208483013c16a824105220a243f582ee846b0b54120804f05220a243f5823505df099c2e68185030e06dc50a42358082115416a804f05220a2413c823300821fac177800d037608d4213840b0eaa1aec0748111006e1ff450d897a846b0bbc16a8279008208d420587550d7603a408883ad130108d616a804f05220a2411980410fd6107c2128bc106d61ff411a827485df013c14c8297051209e41198041080a047c27082ef153513861198041084e102c3aa86bb01d2044c1908a9c899f0c1c258c1130fdd0b56027817104f20a645b88041052e2ce422b832105aa2dba190c2330082109c39042d5809e05c4020829716720c8420f82d5075b0de462142d582e208cc027829716720a645b8804108ae09e420f840b0eaa1aec074811315060034088829105121fac01e81bd04ea099416a4321809e05c40208297167208cc1908c8716cd0c863f5804f05220a2412085cf04ca09d414c817116e2010414b8b3908ae08cc202836b046a2a0c08f82ef822616ea11ac241009e0a6414b82890082101400681bd07120c1c0918855102600dc2a2823510a509060278299052e0a2413c8233008205c42f7824116e22ce422b85e10f5e1d6c205841f084a2d9c32b836a8483013c14c829105121fac120826705de06dc2ff827509261744181818685df013c3fc8241809e0a6414485fa846705cc588853f0482013c682823304ce097c2fd4241809e0c8416d804f046634141338b2502e62c4429f8b270be205cc588804f04660c84120853f1a0a1fac131825f04ea06dc17783238e520682190c04f064609340618d050466099c592817316220104202853f0641049622981248647013c682823304ce2c940b98b110082101414b829906432c1459384570be2201c42a42ef964e05cc5888041080a004c582830708ae2152119c233018e013a153c99d0bfd08ce2708d0483fb362c19040f182e214fc2f88b7081bf05c40b98b5f009e066c6c181a3037a2a0c1c0855113c60dd2020c04f01e205cc0b880df16be010412f8325183d01060b980df02e22d7c02780f1019601045c4826709c102d631282cb02e614dc24f86190c2a2e32020c0b5083e0104191817301be05c45af80f1009e1fac2d986c1049e098c2e389f7162207f45c585f10f3a1e843d286810d6e03641198b81086e0a9c41e85510a960d8c0d18843030607d43b18b850aca217a153c11102e605c45af83790cb22a1400d801d0fba08c440b42338d82093c0b980df009e05c45af8b11016a107c02081fd17161e743d286b701b20444220832304c627dc1af8a3706f22a1400581c1007907f6078804f0536119411988d2826b1eb43d7837b114102d6020817301be05c45af804f01e2032c3f58d8f1492271440e844d03fa2e041bd83750e7a30441af87251ad90106191817302e2037c5af804f01e2032c1538c1f04ce098c5c489f7162207fc09a8b81085a01042c38a488083037c0b98b8916222e04216804f01e2032c62080410922161c618404181be34f40b9817116be162c54281c1016a0104573815f044e0dec1d6413582e6037c02780f1183e2c4412788d31a7a032c1778395083204d463b841f086612c426783af06d1133e0b98387150a1d0408987e701ca1f8a258c7eb09610bbe0b9817101be2d7c0278b1104ce2e2412780f101961fac22682ef1ade10dc21984cf06f21624542838706ae0dd4230873d1a362e2a2c4c44d1a221c6c35944cf82e6037c0b8879316bd0a9e06f8d3d064605cc0b88b5f009e03c406587eb054e133c5888589072a363c6c9844d08ba107c2c38b81086e1b041ab824f04c627dc3a087938cb21f4c542474182e60de41c38375150a117c39e472584ce173a258c4b106ad1b060b9817101be2d7c19180f1009e1fac0cf88c88cb3070468780408b17044c1c287e88b1312e40784587889a14d61bd8ca0899f013c07880cb03fd0c8e02780f101960b6c1268323097204fa22fc6b11a210eb6400882100fe29a20ffc1ff02450bd6360837485df037c02780f101961fac0b9841f085a35bc5c04233809e03c40658419072a1fac1208135075a1254084419f830a0666503818681ef1f9c3f985d90fed037e07880f701be06640db8589045a22dc0278199036e1624111853f1b0608bc116833d0fd6133c0ed823301ee0bbc0088d7f03c2067c29e804f0fd60bd422f8587100a14d217aca9915ae1fc457a41e183c20bd2177c2ef009d16260cc81b7030514d61ca8d8f0912140423742d796a22b6457b8a9b13fe2c920f0c2d70be2078442c432190aa20c42ec885685eb2be454e87d115b50b5e56c8af70fa22a6a0ccc2d7009e307c46487eb099e0c6413a82f503020b5c0278199183d0b5e267804f0fd6098c13a829105b6234a119c0cb03fa) (ReplayFast.packedGroup 6 0x1044d1403f808200fa177c04118390b6e0208d2a85af010460542d58082335a14cc04111a10a5e0208954852b01046034289808230020a7c041029d09de0208a0e84cb01043394263808219fa130c0410f0108d60208676846701042b74219808222aa0fec041043107860208798837f01043ed41bd808219d20d9c0410ce1067e0208678833b010433d419b80821b3a0bac041184105ce020877a82e301043bf412f808214e2085c0410ef9000e0208002820b010460140df86fa037a078c0410e95037e02088b081b30e8c027c041009d02d6020867c809f0dec458404182e605c402780df16be02d4020825f05760612020c0b504f205cc06f804101b22e2c0788105083e114c20587550eae2fec3d4868506ea17841bc85ef06d2042c1908b8882170e8c0b9817101be2d7c027853704ce17340c386250aee072c2b98b84820b03c406f817301b22e2c1b58379016a09e40b9817101be2d7c1198041009e114c1ba87430eb2087c49c85e1171217bc39240f1808205cc06f8b8118e6036405a817116be013c3f587d702e6037c5c585fb0209036606c80df009e02d414d829502e605c45af87eb033e031c6c040d981be013c05a829b052a05cc0b88b5f04c627dc06c80410466037c0b9804f02e22d7c1338b89084e093c69e8ce118861d4c1bc86b106d6344447b86591509036606f8173016a013c0b88b5f008208cc1338b89084e0a6c69e8c85170102d60b980df0466010402780b50bde04bc5c4842702ea093c07887a50d6e11043ad80d908163384088844d1a7a030c085800b150a32ac5c0899d18bd05d6090804e825f037c0b9817116be013c1338121818e092207bc22b038d03c60b9817101be2d7c027824f04ce17045c440b5808208cc06f8173016a2e24213804f01e21fac29d8121170e093463980c3170234f43ef89cf08aa310c1db8379170a16a407b8d3e8243037c020823302e602d45c4842701e214ec5c38121025e34f40ba8971089a17b430d83a1108e141c60683d882eb05cc06f83cb181a2b9a097c17301be0104621853307020f2c5428c0515cd048606f817301e214ec0208233016a2e24213804f18e6030c5c08d3d188614cc1bc83c901ee17b430d83a0816b013c078817302e2037c5af804104ce272c39285cd117a107c69e80870a661d5c1e487bd016a0e82082c233008205cc06f8b81084a10145c484470be22142078c0df02e605c45af80f1009e097c02c8a85030a0b1c5c58233008210142298a11099e34f207bc041080a0dac0f0836881e3037c0b98b8b046601040788b89084e17c442880f7049e03fe3ce87a50eb624e207bc83502e605c406f8b5f009e1fac5088247033e34f447b831d063e1f843f940f182e605c406f8b5f17160104202804f0fd6099c4e587251422067c47b8d3d063a0c1c14c40df8082101402787eb046a03c406f822d04ce1e6c4e58185184a061c503831f0a7e201c07b82a703fa1c9420f829681ef0104202804f01e2037c1338c25046a1fac4e5822d030a09240c38a07100e14fc18e8c730f36047c5a482991785037e020840501ee037c06e880681bf03dc02780f102e22ce461282610a7e27240b8804f01e22ce4612826104ca08d40ba8b3b049a1fac06f82db04e9037e0b8853d009e03c459c8c2504c214fc5b8824f002605d459d80f7089a08d4020840501be066c6c181bd150604141c0850508ce34e44da8a27033903de02780f1046a01043f5817102ea03dc59c8b3b184a03fc126824f04ca098418e853f04ea2dc429e845301be17bc0fe850b0c0d03de06e804f01e208d4119804102e211540978261049231cc5b380f71506044c3f789b3024210f42e740f7809e03c4097826100821154415834b01ee08cc0df88130a7a06cc42985450a8e215462182c901a21fba097c04108aa04bc114804e825f037411981711506047c25840f7809e03c411a8233008205c4002800d002609245418b3904c2044c22a811f0fdd03c613b817101ee03c459c804104662dbc213853f08aa04bc2fc884c84ef03c40208405100d0786244819989ae1112078c041046605c407b8b6f084e08d402780c300260664085844d08161d4c33687fb049e03c42e04199809e06641618c248333013c07b8235184a013c061827705e6093207bc04f01ee0496009887881ef07841198041009e08b41448125033210942138bc106d60db41fc82d5023e03dc0088c3f01720b5a07bc233008207840278235045a0a240928199084e2d4416a8a9b0226047c13187eb01ee0bbc13a81b706450bbe11a87e700821014195872281ef013c11a822d04660b5408f804103c20a240928199084e14fc07b42d583c208cc020804f046a08b414481250332109c20287eb001a06ec4bd853f03420c1c5ef8029065207f20ccc04f033208a600680fa833321440278263046a08b43f5819900260b5413a81b7102206841148545109d041602780c3046a03fc4a2810485ab013c0618013046a0934315831d024e123c07f4199809e08d4116811f0fda21444178041080a14fc0cc85db060e21320ccc23316a6044c54e40f784662f7c5a88a9b022603da092c04f046a06140dd822d051208cc0208405184a091c08f8199063e14fc183812503fa109c5ef41998fd60662144c53f0bf50786027822d03c2124c29f85fc845b)) (q (ReplayFast.packedGroup 6 0x122448440cf85fe0c0c15a890b05f224041868305114e19940b1834305ca05140678909019a11fc12d807301ba034c0ab8866819f0bfc18182b512160be4480830d060a229c332834305ca136426884890bb624342818913019e121c448825b01ba118c2a440cf86060be417f89010c220c3418288a702c60b941a280cf0cd2192c48285810b06243c1f0c5750b590ad618182f905fe24041868305114e19940b1834508f21b6c43e864d0cbe0f841ee82b484230844482464d85fe0c0c18288a7099224242fe84910c9917f618182ff060a229c262890d097e17f40b646db82aa054c036807501c2219c44880bd006219361b78902819f058c3e587cd18b61b84345814702aa0f8c023806d019d17f618182f905fe240418684f909fa242c48985d70bfa19343e686e102a6037407280e111fe0af444845fd86060bfc1a285810b0616bc487454982a61b6c62d887d0cca058c0a384430a92197c2418487120622441b18127120a00c402888668a930f7c1ee890306c624121a4c5c50bf9081e06e830305f20bfc480830d02a61b6c62d805510fa14ac1ed8527060a229c0b182e5099a051c0288867080610041fb890f1206241c33388bf0cbe242c2418485122222442e2873308ca1112069c2e50db6316c0a3804700aa21f418182ff01a6107c0668343068a081c09181270062240c23e83490a32199c48787051a8d0d2618182ff068a0f941f582b5920a243c108c57511f5081e295849b0932123c05f89111206242c0178665118622fc15a8907068211b410888fc80e72404186834302a6055406e8123023e26cc12d847309322444485890301ca23fc0398867005e152446140738cca01b4480830d02c20b9403983ed11fa198462d814701460d2415a820711851d5e1f2866118b6051c0238051019f02ec43340cd819a22440678908819b034c06688928e9701cc10980ae82af05841f1807509ea055a3a0c31d02bd03661fe80d88e67126c16485fc8bbb177432446c182ca121c34545e78bce27221f7c3ef0d81046607081188e53118420e472585e60c6c0b54209937a226410485868e4710cc0b6472187720cb238dc5bb11d51c461bd8aa08e1b2d142298b3e8e1316ec1b9470189520e7a37dcced1776109c58e46e9991e2f02367c5810c951b2e361865c8cd3139c1ee84c08b1b08542c642af855e033406789091206243c278c4930663150c48842af88e614ac33482af002e0cc449486e90cce02f405f80470e1a13c427688b5011a248a198c01708e614ac0b284e506621c2428c80470dae02fc137891710d10cc6333892b0926249420389f9019204f2157c47302ca1b3c27282af0a320cc405342af8dae1b2c137811b055e2402367c473121a0abc05346c1844202ba334c47302ca199415b86c102361b1433484e51236150c49446c18cca17bc22684730a56005c36080470e1a1c2427884ed116a1ba4491808d01791b060b28017017e1b0436786e9098a139437d86650cc2316c0a280cd1206006c43346fb923e006c43946e99236006c43746cf8d9e24741f7886a8d9f006c1f588708d83246400d886c8d3f0b0c08f4107801e0564083467f82720bdc171467d97ea315c075467b8e221d543bc462b88a61c4438a8bfb0eb618aa33ccc3f1306107c6a9467788761832339c48908cd183630684188c33001404c435383520d4a000c0010fad18360008d6e8bb700046cc459780021a7a2c4c0011ae914be0008d9a8a47000439944d1800213421dec001077911c60008d7088d300043db43b380020eca1d6c0011139076e00081da83eb00040fa4357800220121a8c0010fa90d3600086fa868f0004503433f8002206a196c0010fbd00a6000802885b3000416c42a58002183213ac00106590826000870082df0004644416d80020d5a0b5c00104e905a61178a3e81b3017c456409786c2018e60881728003162452186190002000c3a3845500c6331466a40638002176c0b4816b068e0cfc339813a800300041cf80d900c6000444c816902d604e4002816f012a025c2cb83d7075a148c064852f08d2031c1a68351067e082429f82a508e205b2031c063000203641a3835111320ee40f3406382d605bc03187608ceb222c454416d8c3205a40b68675112a1f6233ac61902d205b43ec80e501c62232270c5bb192d0366270800101b1138651d8cb109c1036627080d9147519ce4af81388ce3154c09745a98aaa04ba270cd0909c10c461e480030e8e0c4229cc45502091386270861902d205ac0638589148604e424f800108aa16a2270c6710a721382338c347067e0b8c0b4816b019204da32bc6e9081918ae3da88ea8c4b1bbc0cd461b80061cea2c4c0c90972162230cc3ad140518562a988968b9b1a440d941c9884a07222b7c1a502f50eb62b7816902d60eb22b7c4b902da05a42b785cd089a042414d8a4308a629622fcc0b50ded176e24f85a88ba31d640ba45cd8002127c2d48a428b8302d466c45bb97f6042a2b7c56f146516a629b840e8b1702d43c3458982d205ac09c4587876e0da22b9c42318a914e629c8a428adf03040b4816b027212f4060823709c115960d2818c8a7331cc51d453780061d72270c16902d60d1c19f89ec899f000c62644b18962093c3c444b192c606121d6c0c102710c8e1b980030e8d01060208d068643) (ReplayFast.packedGroup 6 0x16b430886ce811f0bfc18183450cce029a03ac51d09c60c0c17c82ff12020d0c23e848308ee2424488890b069213e428185d5121a244c308864880d30b941a286d700aa051c069804700da02ea01ac16300e900c617f830305f2240418288a70056240c0b1834305ca0fb401880351122121403488b300eb13fc28585090a0a2434489890712161844331830f117e1bfc16940698a3a138c28d830d00d201d4483816f0a02244c485866301c225fa034c1550dbe21f4344865f066a02ba01ac30506060bfc45382f9120200ac481834300620fb42718163068a01a44598073006a02a436f40698a3a138c27f850b0a0a03cc4868913121623fc3088663061e11dc39685dc806b0fb428e84e30a36058c03a8073120e21f40b785011226242c33184770cbd00c628e80170036049c448402b860a0c0c17f88a705f20d0c17280310056219c01a816d00d205140a3804700a224140478017024e03341b18c410c720f1a047c2e505fe0c0c17c8901060a229c0b180310056219c01a816d00d2051c0248051120a023c2718345014a244c285816f1166241c186815507c61b7c34483ef0e96243c47e859507c1029617282ff06060be44808305114e058c018802b10ce00d40b68069028e01240288905011e138c33180a509fe13ec1a888b3120e242c18b80cf07c621f4488865f08ea11ec48480ab9122171408640a585ca0bfc18182f912020c144538163006200ac433803502da01a40a3804900a2241404784e3121a1844252830305f20bfc480830f068a1dac37181510f9a0fbc325890f0b020f82047c16d09c6029404788b309fe142c282890d1226242c1878611094a1dac37186ff0f9a0b442ee858a811f05b4271830d00ea241c13a816f09f6242c489890d0cc61844252876b0d3a1b8c02a865f0f9a054c228864880d324040b684e30d9a1f1c43e869d00d2023c459830d00ea054c483827502de13ec4858913121a184432484570945023e27184ff0a16055c48640698d9a1a7443e87c70dae240445384e302c6081c48580d3116613fc2858509121a244c4838663061e184432483e30946113c28c403585fe0c0c0158867060a229c17283450672147423984970916126404789111216224415b806900da00d4189811b00a21b1c48280a98d120fbc053c90f011715d463c4069828a1b44362811704ba03740af88b2806b0bfc18184991122125c48882b70cca122c4858305114e023c239816305f224041a182e5068a01b401a80a90156051436880f918b61b1419b866104ba0c2c27688b311fa024c48340358932224400c88c3002e125c48882b70916242c047847302921b3436886d303221b143448117015a038c48788ff0552071c51f88fd03121604185821303f500ae182830305fe229c0b182f912020b941a28035112200ac23984970916023c488890b0cca0adc0348017017e02f402381490da203e436b86c504ba22cc045808d11fa241c2c684ed121e14641ee821080d30adc053402b85fe0c0c01a889100620c1445382f905ca0d140b6802b0b6a02fc03680170066230c15981d100d203320e8c8a7014e051423d86cd121621f4103406986060bfc1a2802b017e00cc461803102da00d4448834300d207442258363120a18044888665090e168c20284e3060a0c0c17f88a702c60d141c88c790c0612bc487890d07ce1e3a0e8c43b071501a6018830305fe0d1463f86390b8a31e44888545121d00ae01882ff060600d44488305114e0b940238215002e00ac01988c30566074448480070192326c0344215806a0d1405e803102da01b402384e305fe0c0c4488305114e0be448082e500d218fc48480cd0902052436686d110fa1abc103890b071a0d641e28431085e16cc2038391121a185c27f891311660c3c0aa420789c6240428288b301a70c340aa4035868612640694031860a0c0c17f88a706860b941a2852509ba18dc26c84d5120a046436886d318b61b14344803101a6229c4848891006a01a405f4035802e00cc34388c28063229c4828031121a24240b1806b10ce01441f4803511222b044e884810cc212844c28abe806b049c00b8035016208744614031819a049c4a880170062230c433805107d208740584119828e051402880cd10ce034e0188126811f124424c80cc803b0c0c17f80a3019e241c17c8901061a0c14453866502c60b941a284bf0a2a13242628909121a13ec268816d1216125424888911206038415b81530dba21f436283410232005c00d801d10ce230c05e808f11fa08544ee890e81470c0c17f8305114e147c29580a3099a1314482890d054a0fec23140a387b60c0c17c82ff060a229c33281630686034c051887d0cbe120c23c84871206242c44883f904b6081c48240a387b6149c480830d0cca058c0aa80a318b6198424184791206242c13a8401120e01d443340a392020c340aa83db0cca0b940a38073112221d4051886708061004231c90f056b150c48140d38cca058c172890908fe198428c8c5b00aa051403980cc819f0c0c17c82ff12020c3418288a70cca058c1728345056a242c06980cf0d9a316c43e869d02aa01b403a8867017a005c231890908fe03b4330889107be00c4481446386060be417f890109a2176c486850302af244c30884a481a70bfc18182b512160c1445384c90bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x13b427382211226242c48686170bce17a448888ff055a0c240a1405585ca0d0c18282ff06060be4480801d003600ac01888a7121213241ed81450da61b0c02a890f00d6241c1f8890500a20d6c1d3406b85fe0c0c034c34309e613b4489890b0bce0cc202ac2e5060a0c0c17f88a70036242426482f9003a00ac48081450da61b0c36886af068600c401a83f507f6241c48284f309ce01441ad8913121a0bb421886170ab216cc6144031914e00d4453890909920f6c0b18031121e199c0454031813e242445383ff07f6240c1b3890500d60d6c0288abc8057027c17283431202229c01a8909099214ac1ed8163019a048c018890f07fe0fd41fd890306ce241c482806b06b601a402889db00561462018c0cd068614ac093801702460b944808035121213241ed81630cce0154028890507f20fc4481890700d2197c43e8073116603d4018406989da13d448580f511650156110890909920f6c05886a918b6051a01ac909099214ac287847d08fe11d4481891112160fe41f983ff0bce2414483890f12260c3c2c181190d9a1f1c4dc8c5c8037007418182ff0036243c1ff8903006a120c24280ab122100d6182830305fe229c00e801b121e0fec48284cd0806219c02883f5120e0ffc481852b0a4e0b94015874f006a0d64094836f121a242c2088750806b0b9417f8303060a229c00e83db0036243c201886707f6241402884cd0a560ffc481802b07ea241c29381631876110c2e289110cca146445f84e712161044486402b8dae051a00dc01d06060bfc00d83f907e2240c483802b00630dbc485402b86060bfc00e801b07f2240c198830305f20bfc4808305114e00c4486802b04de007400d83f1120e139c1fe8867098a199c29583db0a4e058c1a182e50b8a0d242f384450baa244c2098465061e160c0ff8c6b19060454448402b86060bfc018890d003a006c1f8890709ce0fe44818305114e1314333852b07b6058c17c890106861b3462d87c70cc2120c48883490bce17544be891280370c0c17f8305114e00c448684c5003a0f6c1728339120a00ac27284e709d6242c48388b307ee0fcc433890300a208840a389950da601b434485b70162006c448402b86060bfc4828305114e00c448684c50cce00741ed816305ca00ac48880a3116600d4433805100aa051c637890a806b0ce417f8303060a229c00e851f0cce00c448680351226058c20083f71206241c24186690c06270202ac66702c601440a3899518b601b4330883b090e224201ac30305f20bfc4808305114e00c448684c5003a14ac2938343061e18442748035122217141a485d50c921f2c35084a3080a111201ac4e906060be417f89010c220c3c18288a7098a199c00e83db02c60d0c05188b3006a1f3434586c108f22244047890a806b192432585d70bb2160c2c2890b11fe241c47e8093020100c600e852b0a4e0c1418182ff114e00ac48880350c62185c4898055120a1334018890b0822111201ac30305fe00ac488801d006a01561fc82b4806b0c0c17f802b060a229c48284cd006a0c0c17f802b12220074295839d0a5e0ad201ac30305fe244400e851f0672242c01889c1122500c623c8667003a0f6c182830305fe229c0b182f912020c3c2eb84ef1906150c2c1890307e6241a015c01d0a560d0c034401d85fe0c0c18288a7068600ac2648909003a24442498068803b0c0c17f8305114e00ac262890d0992242426689050a1a12fc1a2801d116613fc0b68491056a029a015c30305fe0d0c0158903006201d4487803502da18ec3008330806b0c0c17f8035122600ac4818075121e0fac0188305114e0be4172834506720154246849b1216224415786171355015618182ff0056240c03a8331121d00d618182ff00ea243c018802b120601540b684f1006201540b6830305fe00ac4818075121e0fac01a8305114e0b94198847302c6123424d890b019a13bc045c5190dae051202ac03506060bfc0158903060a229c17c890105ca0d1426e84d909aa2414484890d08fa015203ac03106060bfc03a89130b22022a047c0f504b5022e1a283390bd618d42d64075868a0c0c17f80750116241203ac031014a05b4047830305fe01d4488802b12060c1445382e5074602a427b84f309de22cc483890b0bb6123c4848891019a0d6c05688ff0bb20d9459740ad82020234433801b01d902a618182ff0056240c1f28031014a05b417c8901061e01d44888483006a0c14453816305ca146432f86d70f8e02a42c08c5d0bae242c2ed848f019a0512054c3450b5d01561f281630c2219a42748757120e146403686d700aa034c0a388b300a2023443340a586060be417f8901061e00ac48180751222120c01a8305114e058c1a284dd0c7a135448285ad121a0f942c0861109d21eca047c345136d01d61a183450b5e31e431c853b0bf500d617f83030cce198c4878913068a16442d7403186060bfc0158903060a229c17c890105ca0d14018890500ea00d433189130a1613f409d40758a3a0c0c17f834308fa120c484891100d31714300403587ca138c0b187570a3201b402a80d3116613fc285890d12261844260403185fe0c0c17c8901060a229c28e84e30a3600ac481816305ca0d140188867006a22cc18680690f9e01d4047851907be0fac483890f02de13ec2ba8913121a) (q (ReplayFast.packedGroup 6 0x187a12dc62f0b96096c2f2861e84b7089c0ec862f0b9634dc17d82c505c209b211fc22f0b5d0396317822f05b205ac30f86530ca216bc29585fe81c719d445180e501c6220a113cd370c5e172c2bd84bd058a1874420831f05e605ac2d385e50bfe147469041178d92045a110c3cb0aae16ec1bb421d84aa073439f865a8437228409742158aa61e7a109c38906d6125401c4211876e31ec2c342078aa608d42d0856c811b023468e81ff933619020fdc37b03f30a5c4d2812e83bf275c628891514a107461c08708832f273c1d6836c83270dec440419184fe32420b4c2c7023d059e25a880c82cb18bc1b48d5702d215e20b1cccb1361058624d82c90bfd057e37d86e9179504565868b3304aa2caa000c0c7000103c612c879d034e32a43d340e1875e05b206cc98303ee30fc1f980e081af07cc11940bd8b460eb41e889bc813334bc54c408d884e09644cf408b8976032405f8d0880c319c41e5874480670f441ce402781ae009c520808d137e01840b28167006628e41be80210cde1cd4045408d81320f24046409993e2035c04c80d913c9026604c80271482010c4ea8469097229744a78a470aaa04bc62986b706ee30b422680bc81b3301406bc0270192290205ec41f082d02660198a39062202360138727148101862268033032228e202bc0c90972106a019c033004e29044f8841f00ae018400489e5011a010c4ea805589720152046c21b036501860138c8d1481015e4df8027148205940b181670066107c4f880d70d661a34337819d00420de40fb89d50086279425c89671132293410c8a468067009c520803314020314306403382ca05841b5837900660bd40734033804e290422680c90831009e0b280331402009c0b080e70d7a1d0c63683790d761d540af8a390f7e021a019c0c102be28e4003800b001e26fc4f28033083e018402b4033804e057c51c89e50066010c4ea82090772291c6848a5d0aaa0782019c033143e009c43d89fa80c3010c61f89d4806700cc4f8405782be28e40b28167037a19bc46a80208067009c01986b10ea61e1401986b317f6057c51c80270edd00ce0308a19185a107c0af8a39004e0dac01980d5137e093c4cc805680c3009c29f8193083e109c529853d149a018406a824f04a63094518406182be28e434686b7149604545238a5d0c5e0edc6bc836480af05940b387ab12c2007a013c45314ae14fc4f88165143e02644df8027143206940b3801f0d2e1a342298a5708aa280402b80d4804f0264013815f14720dac1b484d70746287c22a8a01089a26fc0cb80610306061c46f8109011a07dc263408d82ca058c0b38863110e0ff4118836f017a02344444061937e057c51c836908aa2804226816302ce0364030838110c901860e583a300c21c644ea80f113c9065e2298a5708aa280413c829b053e0a3c518823b0396076c4ea80f10e0a27920abc713115d009e013809988aa0ea2019c16502c6059c06a80d7049e107c0c2818706da2544019830110c5015e1278253117a28c2013c9bf06f205940b380270d2a0082013c683137e0de450f8197013212440b28167004e1a4439e83730d321bdc0c6878b02be28e40b1836d187e0e8c1db89d5148e015c440807d02ad065e4df81a3034a28640c2824f13e205940b380d5004219bc359409986f205944df8167004e1a6437b845314ae11545008099001e27944b6853b149902661bc8165137e059c01386910e7a0dcc1e486990dee06340f6845314ae14ec1c98a4d08020f2c04c89e4832705940b189f301ad06460b2816706fa2ffc010415f93e210940af868d0e6e0d841d1815f0d621d4c2128c09081905be1278a1082bf109461641578a2e0ccc197851302ca059c0d48381003e1a6434886f70e7a06341b981f90dfa0f320aac4530d1e0ddc4b885b91291054e1bd870882a30a0c6bd41498be226220a3c37b028505162f88459050618b20a1c3cb0c2904a61bd88ea824f256c1df81df14a20f5c1aa857c82371b6446b8718823304640cb818282330ca4116822302d607d40ed86430052091c0c988448107010c0508083037904562ab812e821b0bcc1de410189f60fc40b640f98632061c0c282bb068d03d61bd89fc81e714dc20540ed84ae1c3c49640e1875a0d8c259839e81a72fcc6728d10819f109c20687530eb61b9442540cd830e060c12781a31a221f04511405d805a017411f40bf89720ee41d783b5086605b405780b18a121c9a057c13f02720bdc2b340ad8972148a055c94f12b613ec1df858714120db42488c7702d902a62f88965021501a6034818c814f0e042b58766814b316401140a392c20092049c769193e28aa047c1390e8204f2045c93b06bd01de66a8cd11a1101d61d18d0880e7314c2208ccc80d719b40b9406980ee008a02ac3b9073d01461ca85971b1d00d64e9815e8063089c05d402f886e0db2015c1a5003b0a044b440018002239a00dc30305fe0c141a188a7003a14ac00d802b10ce100c200890f120600c40668127005e151c461403186060bfc00e802b10ce006c4848403121e199c172834305f2240418288a7006a13241ed816301160c0c17f801d0056219c1fb89070802240c2018069121d00ae00d801d05fe0c0c18288a705f224041a182e5005600c4288805512060fe41f983ff120a241c487805109e6) (ReplayFast.packedGroup 6 0x129e5d884cd16990556140815485c303f40488cd5079212f46848077163a2eb412982e1015e03045a4827f08aa2fc45f942e1829a05645a4827f08aa2762048c0c7097a3354170809101f50bde3778cce81fb03f417b8cd5079204fc5678ab9094e069c2668ac313a629cc268c38108260dcc03784c9832a1cf2253cd09076e2b5466a83c9020a0b5422984c885ef04fc26980fd81fa335468483c9094e0edc17b8043054a356c053827f14f6274c57142f7846e02d43768d09076e0bda253cd09074633541e480fd094e010c4ac8aee894f0f2411b82ad91c20dec26840fd8a0e04fc6b480fc827f12f466a80c7027d03f666a83c9097a02d408286ed08aa339c2878d09076e0e8c4e980fd094e0ab2283c4bd19aa141c0218aef15da31cc09fc0fd027d141e66a83c9097a000c08284550a0e143e09f8b468a0f333c287413f818e0b8409f85070c4504fe64a82e10ee604fa287c0dd16ae2eb407ec4bd192a0b8400380fd027d143602180028a170e041a8450594aa0df464545038c6631fa191c9a7064513fe09784fb8eb6314c2298a6e89f321ec19744f786fa01ca27ac4530f2a13ce2128b0a89e32ce46198a8289df14ec5b844eb99a62c7a274c4e9073a0e8425983b289d30f5418b83b30e01139e39d8a1689cb0edc44c89bd093e0f2432b44e3829a042226cc55315ad135e44c89bd093e0f2462444c18502162a17bc4c1034e0bdc04d8bb08983130459044d395a22b3c55d842504a6298a268cbad05ee2c72266c45517ee32fa23dcc530eb611ea06bc3cb01ad132656b84c58a762b6a260c1a7013512fe3ae874708f711ec6a242ad94fa0ab457e44a7976233f45484449875e135c1db84b7089101a60d28ca706fa01a218cc1a7094d00ce1dc8033063112ee372823486d30e1c1b444af816a306c37b824f031e09e412444a9870a07f200ec1a7179a007458f44a7839a16842a9857087b70f6c1f3414b834e0e0419a8975029512960628c0c894706bc180417f82fe1d9a168c62505a1128612788bc893706a43a44479834e11e2142c2850e91124e0d2874889230e0438d448f8eb2351222fc45f0ea50f1622983c4891b33bc338448b88a61da2132c2650c4e121e1d187a30b85121622a827f0295120e22a827f0ebd028e22a80a289032874475447d9aa211f223fc453070228743d5447d984611ee3e088ea88f31d240cd82790dde32f412444778c4a0ab223ac2810b1602d412786f71982061202dc98d00b624c21d2c3a5012d11ce1be8a4488e30694085817317f21b940c789750add118e0318caa88bb06941804457926220e40bd4029837600344bd80290341028e08980a288a317e4615414383e6050a227c4b309520dac1c3c389070d112e0c7837b0ac500e624a8491007111261e3843b0866162446544378cfe04fa091c52b024510c60898b46885f141c29644198cca095412885d288270e046258992882318742838d20881b06fc38f81fc880f10f461f430b879e0c2a201cd7707ff0ffc2c34303985e2264181857c862f0f4418b4303860627aa1fdcb8303e62bc21fcc51b0a3a11121fbc2df073d0fbe26b872285ff173c17f85ca8547003c15143ed9376216c29443eb8b422bfa17fc2ff0a510bee49b82fb03cd0fa628589c087cf10ec20a43e58e2a1dda1f1c1870786345a115c22b0e5d0f860e68259125d0f7e35f8d32870f0e1c0b6401b803618221edc8b908e2284a070c3b501c10f360d3801c878313e42808398877b0f041de43c583c21f0438d40b7816e250a1dec38706d10ea64b98172874f19c41e5896e872f1aac588439594f60e460218a72871b0734569438b978e0d9e2aa8bce85bf12b416f436387760ec40b6435b80c60d721aacaf118c62b8a1a8c1a90a9d0a9655c82a515c906e60db81b902d50d261bd8072817b0edc108889906da31dc05e8444868b31b43e080868683032c2344337982a12440b64135850a116409a4335859205fe0bf87aa809b0134053433388a6109c0794331819211a2197c45319750b062128d0081d70b04392405f80be236203fc38906d501f61df81f080f71124168407980f219f407589d90d7a01f40ce407980f21d1c1bb807f00f6170203ccc4f10f601e45fa428b8516092218ccc3f03ee260c60a8491062f0f540b6431398e62da2188c43508ba105202ec2cb00b90c3e67f87af0f521afc186c67b01d10c2e1e9816c8613173401243058f2e344a17bc1a705ee334a180c62519a50be63b28cf885ef288437642ed839a0a52172cd6b15dd0b7e253816c85a7107c072815e85a30954164424b8d022732029c56900a503e612580f904910b260d7817a858f109c07642c587021c4215dc82d030d07fe21381fe815b032405640bf819202fa12ec2c104b9041e06081068203134c08042b78a1634e215ac6ed1095028e1c081a901461eaa159cc7316390abe6398b80855b07343e442a98ba2103a152c1cd15e50a360e68bd0822f121c15b811705190a3e1eb8cd484b71c3422c8455173d089e05a88ba81cb089c12d8d3705f618bc2e582c501c909be194831b0c3d09b6004809c80530c6c014425b84b6335212ec22b18e1096e317857904b60e5c310425b84ba18bc2e58d37058a096c2ff851d063e1664303425d897a187212dc62f1a6e089c17d85cb058a096c0b5865105be))) (q (q (ReplayFast.packedGroup 6 0x14fc46e80c10ad614f4639858b02ba07945df8bc3175a2c745a48453060507960608307017a134c0f28ad715aa10bc56144d397b62d4c5ea842f8aae134a0f2c1e50a920f120f2c1e50c8e114c2178927039a2ec2217c64703ca114c4938527039a0c0c69a415d885e0574298458b91ba03042b58c7316522f145f18bb916aa094c141862b17e512061c081af09010c4e5df831316910b6e5e48bcd05b62d2a2bfc5571771086e1c0821a8ad714f403a438d871a2f1a17ac2f51a6515266918bd08a4f2c840e68aba82bb00440ae45258a4e14ac22245018b0201d2279c0c50a491226019807882cb0edc0b2446f8ad61b6220ec043044d106e21183a48627155c270430f816a16a2181c283061d081e4de85a306060ffc1ec41078086081a03ac0750192041c03a831316cd01d603a846900ea041c20b8b6707fb0dec1bac10b17f60dd449e806285b7116416d43b38972106c20e848908de140439341f986fa07e2156c729076501d65b48075020e0ab45b341058796041203acc3300e906d668484bd015d01d65b68b6900ea2ce40838b67150613cc0da4075820e2d9c541837d07fa329c39e8bfb1822042c20b807506b90ff61e5870515c90a8e66a8d0907920e8c412410187fa0404151453980223232292c4650839081e050898f0379041e5b68207076e261408342bf876e26c2083c207020e2da426b82be862f0c5c1d0450b887a10fc1d68487862e12cc1d043d18796010c29c4207820e0f445b58b0b040e2dbc2a9823516d214fc1e28b70840f154c383825704320b2c34687590d26121c1038b68890f109c13b8ce101b6127c69481410279081e103808b16e5081e12b8627090e081a1e8c57f16c90d9622985e2820f15fc5b28b5f16da01dc20b8106846b032433b4107961614945b482350a162dbc1db89bd1132168c2a483c907a2127c25583ad13de311c0b683651672113424c81068a1709dc24f8898846b14945b48b6b0b4208d406b866b15ca142c5418c0509a634a22c2c4270b61149629283b713091496585807716e62dac0ba86710d26314c2928b6f087612e446345258a4a189c12b8d1516e2170c13f841f138a2ce22bfc5850122105c2bf4585846e02fa1eac37903ed059e1ea81668b070f2c4a5457f857e02b41e28b688a2b0edc45c44f5835211fa05fcb5f017e2d9427a85148af7109453483c90d5513d62a380510af62da45b3837b0a7613d45b8457b8aaa14ec5b48b6b09ae2dc22bcca6d161d15d602183328ae315545b543f7876e0ef41fb836c8a8f2d7c03b841796e6155c5b640bf8a8e105c05f4569825e1d6c22a87c509c1105e09784fb09dd02fe2b48b77017e2dd41bbc15307921c9a05fc12f0192314c25c8727130a0f2405f841706ed15a60288b688a8f2d7c2a38b6516da15a45b38b0b06f615b621280628ad7253415145698a92031c6028a83070206a40fe8b6b137a226458583c9093e028c6248c4716722dc42b1c44d05361c622a4cae501ae08245b5454796d201445b2454586f6018a1b1c31706c60e722a1c76d137914de1e581f30825133e3d58c530b5104ae1c084ce80a706bc1c287671456008c2a7805302561692020c04111ea162a297c6d5183114b605a86ed0ecd14a60d486ac8a4b189c12b85be8a4707040c145198aaa1bca28bc043158d145603b8b7280a312e4028451383e6155c35645118aae2bea20bc44d082d143e2ab8d0a86bf1d2447a88a481ef061407b818680c7018c1af44c1898223d44a044dd830a254c0c344338be604ba1fbc43307ed0656021819486070edc18143e9875e0db2195c32b07d10fb626e83ec827f0edc2bf402f876a00ba093c1df024d0246048813e81d70894075450782ee01da046c42701190b6e14182da89e3154c269430d8e862fec35e830c89ab044c00f44d388aa12343e081e0816702cc65242a988a60aa2268cbb70a762eca266c0db0d1a05d2100c20102d5129e317826e8893114c57c4415818a2b8a1a6c45918250c6630f84d50c110b86149816a853314ec5df4275834e23b203bc077019211a403b4079896e26c41d08449076a105413a836a80ef01dc03c8b68837f0e040df419581420e040d480fd832a06ca03bc4bd19aa342407e83a3079201e403b83b912b22eea03bc29919aa12f468480fd00f20b845698077177622645e38705039a2d2c13f8d5a85c30a6403c8cd51a1212f404880fd175d0a661988079053234241dc807717750a6603c8077097a335468480fd15e22b4c5dd8043076e2f1c0e6829881fb03241a6407980f203f468483b916ce01e41568c7300f234241d18cd50792037441284f0855b318c59c407981fa34241dc8cd50792343403c828f0e0a0ab45a48bbd06322efa156cd090e0a0e8c66a83c918e6209460282e080f334241dc83a319aa0f2409f82ad12b22bbc5a48bad08aa09fc03c42ad827e34241dc8cd50792274c03b8aef1526069426882ac85c3318c54041bf835207f207ec2e101fa3354684828f07922db40df83b716d61c142a984e116710b8607e8ac501fa2b940218cd50792041422a8b3913a600fc54141bf81fa34241d18cd5079225645b340fd81fa0b846848705076e33541e4828f037e2b5456b8ac30633154c27041bf85c234241db83a301fa02441478705094e073418c84cd037e2d3a18cc3191765) (ReplayFast.packedGroup 6 0x2eb41be853f014e0e8c1ae873517f6170424540a7873a0e7c25a83d907ea15f40e582f680ab015411a853f0036024c29e8117076e168c4de83c907b20ffc2be81cb014d045e55184d71551037e5dc85551761024e00d853d152232dc0d5405581260cc4103801b01260cc45dc8bb51762189c25c80550aaa0e7c58d8acf07460f82049c01b175e14fc240801b815a006c570801b04a614fc5788a7b08920cd200dc0ad0035014e25e8cd50a7a14fc208401b8126006c29e805301be010c08b8bc9152a2b4c1e5812f18a6329c1b983d51775045e02981170a7e010c0978c53038a074c5ed83cb061226440fb41d38e36160c1bc81f70a61071656b858315b5045e54f8a990b72088206fc26300a7037c08b8043038a014c0e940a597c615545ea40538b0214ec021805303ca2f8c2aa81af014a2f540e5820912b60efc2be8bc30792167c4f441e589f6114c376878b17fa07942aa8429164107965eb81af07021574052405395ba2b6c2aa838109f60cbc2298ad511d61bb43c5869b066a135c39e825115a2304402941d3953e16fc539855508a62ff454b41c5811a14fc0d6895b129e0f2424f8c49038906b656e855715ad037e06f81178a7a34b206fc0030b660cbc08b80df0b7d045e2d980df0b4e000c1978ccf022e173455641178aae14fc55b40938036024c08b41ab84c601c60978c530d3206bc1c0802300e20dca08bc01b19aa34241e483a304c6010c08b8cd50792074208bc1ab01b229ca052c0a70ece06bc1c080710149037e0de8bfb016a1e2c37681168127037c02180928357256454940939a120e8c66a83c9097a14fc29e84110356154c5ed8ad715322f24229809307722efa0d5c3a315aa25641dc8cb281bf000c66a83c9097a211c29f853d0b6210441ec80d90a120a340da858b1945006e056801a80f70df4393898507920e8c4ab401b803601ec5788a7b15ee0a94577407b81be01ec00d81e50356011c0d68a9504aa057c39c41ad88460a940138a9f1386353412a86ef0daa05f40bd865b0f86085c17382cf055631d43a6855f03a506ae00d8bbb003601ec06f81e51526011c12a8027178a28f410e8bbd077e253c24f827302be111c58e8977133e25740ff82f905ce0b3c31483ab035a06ac365421d80362a4c144842e83cb079410e82a5052a2b4a152c255035e15ca0f2c2a51525037e5e5801b00f6037c1648bd312b6253c1e4849f18920792164cbe10aaa13fc0f2c53f17bd037e54d8bc115b2033e021832280f7006c03d80cf01be34345e38bbd152e14fc2398bd481bf34241d1821d054a037c0218ad308e60792152c29515a108765498a9514e614346a640cf9a120e8c66a83c90a7e033c10e8825177508762b08bc308a6057c4b840cf9526158454a407b803634241d18cd507922a6c4128bc0803702b41c8801b040e01ec57b8a6105a101ee1c8801b040e01ec5e38391003601ec5e5836705a101ee1c8801b040e08740678bd7164206bc03d82d10c260be2067c21d0722006c15283b9019e155416840cf9652302406742a584aa0bb4144853d15ad0a2612a82c8843b0e4400d820717a60e4400d8be1164a1554251401b897a342444c83b507720a2457b8af315720a9412a821d00360b2c3104289897a226468483b905120a5456a4289897a226468483a30772165c12a82c90a7a0a222cbcad919fa2f4a1c8ca7b0b2e0e4454a42078a7a081a1c8c7210b8a17441c88262839b05f40e68a728ba32a7c2aa85cd0006010c29e8a768b9b1d1c3ae84e5152d17162e28d2f04c604bc0218c530eb6139453a45c58ce20e4405a4597897a342444c83b9153629ec54b8a7304aa0bb602182ec89172f945f4848b17d50a561c08596851b2c8c56b8253051a0a522e0c3cb194d045e2148381035e23ac08b43098796160c6538bc285132f4467e8ad6822f0e042a883090512045a2dfc53b153916e6229853f153916de2a985688b6b115403045b1999e00fc2d8832f155d16c601f8ccf155512ee1e58106859312ec16445af887630fa2d6c0b1011d165e0d780430b2d14b602181cd0a59169e2aa8553156916961de862f047d165e05080fc8b2b0edc684459184ae1caa2bfc04315a514e629c802c8a93058c5e0444f8afe2eca0e2cbe30aae2f6a0aecbe10aae2f620a8c37b02a102360e28548805b2374063802c8067127c046402d80662ebc29e803311ba01d429f815d179a33ac12980c119aa2d2c1e48283129200b2019c53d11ba00cc2278cb718e62eb429f83c5176d113e639831784122eb2019c8dd02ba14fc639803317860c5c63980c119aa0b4c6618b48862f31cc65984fe8067057403a80bd0a7e00cc2c5407f889e01fc1da83168b17162c66a8d4f0792094c2c68455192e32ec18686ef050605f45ea81cd15b5163669a85531a49162e097856918a61d6c69d8d450f82162a181c455025e078462983028b170aa44d483708a632f6c54c848b177d0d8e2438362847f04fc11f8c2e85ef0bdc3b3452799462f2226cc4d915a90c8e1be832301bd134e54b8553153112065488bb709022ed216dc0c11695057646e80c711ba03040ae853d179e14fc16d8bae885f14f45df4303883e1be20aec8dd018e237429e8c7302ba2efc5d68bc518e6030458e8b4908aa0c0c183415d80660572183c53f1785079629f8ada82bb)) (q (ReplayFast.packedGroup 6 0x98c046853b01490f7e56a8b4d17aa14ec0468705083a2bca1d8c70516990e5619683af076a259c25a80e1075a267417f428984fe1154186828905910a661ca8095019e2eb41988bbd0532106414781f885332ef405a81bd07c219c414c4395819e2eb405680cf012a029c58e8bbb04c6106438282db169107e60df8bbe822307b413c811082b31c142418b488223027c0888394812b033c2a18b1d077a02540568bba812b0e040d480a31692003c0ac81f907920dcc209873d03da1a443818094872b18646ca42db84fe11541ef82c8836b15ec5d74191963e318c58240cf815a033c6398baf152a31cc24582da819f064406782a31529033e0c880cf1a9629fa067c37d0af6318c58281b502b2033a0fcc4e1073906462598a95175e2c7c0fc8d2d07160e540f883d7076211bc0c88b4a83f307e454a44b3897e10940fd84b3072912fe59484bf0aaa155c5908b2318c60e5458283d703e213861d8846e897f07e453f44bb86fa15ea259ca5507920f5c64e8098872b033c1ca8a9515e215fc1914395884a0e52067cabb14fe033c57043959a02295443d83c9193a0e52251cc6308c72d345828b5515861094040444986b2057c231806306fa112454b4463963e2a542318bca892f2bc4576832f15f110de1908af2816312e421b80b10069124623289c50b8e17b2245c4f70591121e0538127054912065f0855517a51126539841b153503be3798ac2811303bc628800712b60224528442f98c62d4c5a8852f1a9910a661c8ae288332b440218aee8823076c0c143ff88460dec139c27314d103be09380ee87d307d40c140ef92b62944077894e87c32f0c3dd8bba87b731cc5a543d5977e2eec5de85b716910ef65778ad1032a2a4a1d5caef177a035c5df43198632188a1d2c1890d5a14ec172432f8a5e0cba1cfc51d090d0e462588b52871b0b7c5d743679a120ebc1b383d919a90dbe55380d715490d9e28d84b30c9e232a19ac537032a2b5a189c31308fa2a540ca8ad286272a740ca8ada861f1bdc38a88f286132bc423e8af885ef149c092847d196d0bb63828b4e85cf2b5c0f98ab885bf0c0c5a342d1830e0b3e0c284dd045604f2020c5590aaa010406f42c98dee1c5447742bd83e612ea10cc2190a261a4c0d18265830a060c12781cb04c906763798b4a80830e2c54f872115ba010c4ef804117f606742588759010a007c3dc40b3801202ca080c52b02010ac60048996843b1c74030419f805a2d8a0c5c53900c1006e0bb801a805b00b4030410785621062041c61b01e901c60388ae4810315541d24071815a2da40308b5f00ee02b404080710106041c4a7895b093e0f246248b70820f358c5b880030e8e0872041c20709fe2dc2040c07116e2114c33c8d630389007e226827903661a440cf86a70142007c1b78081004500e6005803903310206010818b0222138c040401f84f2010c0d986910142041c041818b029a355400f42ab98a60a263ad83448443010c18742178a2a10ec1ed83e9005e0b7c17f84971425054e3938cd1130901c629d807480c314f403a801b815a14f40308af100c201c400d809117920f2c6968152839314fc5e640618a7a0a2403880610a7e079457c8c6905dd018629f807100c22f6c229821715320df40e48b22822f0df454e406180e20a2463982ab008601842298be30f62155c08b4061879601841108c4717ae350c56e42ab85120414229850f17c501c60388bbb00e22bbc29f853d00e20a241528bc3177e16ec2c142a5977e155c5e242298ad22d22038c22900e107461c5826280e314f40388af100e20a240e883cb1791074669681d1152901c603882298452006a038c53d00e10a565908555165102165aa8555169901c629f808500e22be208bca9d022e2f6a038c20900e10a360218ada80e304941318071153904965ea855317b502161468209010a04942b48294824b049400d4295892229e2146c289051a135c046428d825e314c2c1849115310a26048801a847f30bc1ff823e84e70f2452a421d96ce04a45b442078ae22dca0ffc55503a1006e00d856a814f2ef42aa8bc480772b542aa8adc803702b401d801b014e1ec46398af083cb144457a403b80762bbc053c53d015a07fc0f2803b0036081c0538b1e840f081c10bc0a71791081e1e5837b03f629a42ab842505a62f3a0ffc1e50076006c61b81ff00862eec5df8ad1079634344e98313178907fe001874717762efc2c1830683cb02b429e803b00360794293810b17f62eec18a8bc883cb07940538bbe83cb00341e581e509c21ec44e98c73169107966598c73000d074e1e5855302a5029e63987b08077029c01d8aec814f082405341c5800612fa053c03b014e1c840d5c26300862b3a053c53d196d024e29d84bf176d02166ac8af4807700ec61b801a807700ec578803b003614f44e9820915e62bd42788ae280771c84104853d010a15fc042801b13a6003400380b5000606f437687470d4a13ac1c681a302fa00ec12983cb1661021600d800d010a010c4e98ad5158616d456b4085800e000c1318cbb08aa163202ac0030eba1d1c272403d877a161c10883b7047e16942818d9c807700341b98379007600f404f808503da068415e849506d5006e00d8aed00aa006c0498a9100f62eb2049c53d0126015400d80a71521045e1e581d0814f) (ReplayFast.packedGroup 6 0xfc6028083012a14ec1048d4b08322f041998bc2812b020c02880a302be02540b483ff0901028e01f8c05010614ec05480a3025d02a623d8adb06422be201fc083007e02a459280b794fe11cc6a040a98106352c01fc03f01062f04549853b09ea2f0a04acbc1014e09dc16b849f12ce106201fc083012a14ec01f8b2916422c9c2aa83c4807f14ec04a80830152303401f80a3814a120401d857514c100fe60680ef00a205d409782630eb204ac0808cf9084e127c09e8111049e033c05180b5064200fa054c53b0106025405480a50902021421388f111ea02da054c18902ea1d64003801512ce127c13b840f08aa2d42041c051163e2f2c054815f177614ec0b88c0515e215fc0414171979a0d4c54a40a980a202a46028af10afe08240e840a980a214ec5e68bcb152a02541c580a882d3025c527826082b3106427c4157876e08fc1b685210575002600480fa82ab097c02c4133884e117c6704111830e08ac0c240ef89ba0bf426d856706d9033e56c8add15aa02d63138555075102c60b581f50a45028e54d8a9f152e359c0b9409f82d6076c291409d87960c1203fc9cf065a142c03f409386da0dac1c480e080972f346a58b26808300940258093005e010404e84b10592314c3ad83450afe2bc204ec20913a610a4649847519ed010610480410592314c3ad834507160a3c29340418412274c020828f1925024e012804b012602b44e980a31a12335425e83f1078e146c26f809f013a023c05a82c900ad027e4e98c05051e027c02b40a3814e128c1c5409f87aa318c2934093804a274c02580930662032425c8985130e02c41dd80af0672130c2d6409393a6024c04e887b016a0b245a48b0505822d2a04ec41908520d54631857e8127274c0048c0500ae09fc164823b08821d6c0ee81d9012601b41eb8967026602740f6820517ea05ac37a815700b1024e68482d30746021c1b08bba80db0a946398d2c80af0f6c5a4404b804a274c02582d70de610a2025c06d005e00944e98093001203bc0cd86f3021605c435c8c4f0daa027c5a68b4b0d021a1447982d716a60d7c13e827b0146015c5a88d090a76095c21383a3169e036c025821481472d4c5028b4d004e16cc29d8b4f0146068c0c1884511b603362358ca4814716840c681fd081a15340f7837f039e174a049c20900db00944e9812f0de62d24561832115c630144c383da8083274c1048084804b00945488025019e01045498079152a11f454e853b153201b454b84d301ae15a453d8705150101b60b28154808300940678a93008200be1048235019200ba020c02514e6033c5498a9514fe01040218a7b0e0a0a245404041952a12c4540870514f6015454b8041044d009601280a300da0a6403c815500f22b3c5d7809300862bb41478705196e0b7a036c0250146033c066806d00f205540b4811102b206540218496832b056400180b50eba1bdc38a84c1164e0e445e68af90eee007c43b41698a760d9a0aac3b70422161c1b68241088901b606780250146033424480bd00da055458f847d164d0566569847d15b505562448111017a0a3c66a870505ee0f240aa870b033905565a5815516a504465ef847d179501b629d80d3022201b458f8d4f06050446036870b0a4e1bca036c2ed00da06fc01f40d397a606fc5ec40cd877a2c745e082570662057c0ac8bba805f00bc25c82d105f6131c1f1813c815306a41c080a88147009406780a3175a2ee458d809501be2ec42d481ab0d321adc5768705168e0b7c0668baf05f612e406482ce8147009406783e101a6082405180570852040409581111ab904ae56e804315f50446104811100862b5401d82191a2a2b5c14084c482232bcc530806b1a2a2bc414084b909e62be2080cd5f15b1028e012818901ba09fc11d82fb030a13740d18169126a063c19c83430dee1bd415086990e26028c3bb8b290a322c82051cb2515b2044c26a80491109015e051809f04ae1c140428b55169a05cc313806b0cda2d2c02b85c280d71554035858481a72f0458e841904ae1c145a4827f0e16034c5dd8057883e015a07ec3d703e2259c080846e81471c145a8409f8e0a2c1204ac3b70422161c1b684030725009614c8095004a027c03c8acf17622ebc049804315da0a3c0df8bb28127000c1318093196d027e0128299012a037c567809f00862bb411a87050719027e06f8262804b0a6404a8189042e01e4012832d139e0ed404f80a3092e142c1cf836b01c226742e785cb0a822394135826907ae259c30b859d040a0802051c57f08fa0a3204fc53b19aa0f2404f806d00860b9c56a823315ad027e29d803f03520e040df8bc915ea1214176403f978e2c8457980a30761009610b8299012a01e423a8025072202d437b8313035200fc1c089930612027c07e4025896214ec0128335016a1bdc25881a90ce200fc1c0899301fa2d3c57a809f879207b404f86191819009605a86f703661a4456a8b4d007e06a40958381032a23044c983c901fa0094226811115e50aae31182b70275085e14c8217053202541f082db05562b4c23e8adb0a7606fc56b42ab80860aac046839514c10aae02182db07be11f420982ab0591104e021841315f214ec0df8af488271c145a9853b037e2d3a1efcaf10e0a2d2c13f849a85b72f1c590847d05b60f7a1f0c09508ea)))) (q (q (ReplayFast.packedGroup 6 0x107c5168b468163062447480db071e000416280b101ed036e06980dd181a31cc5ac40b18352000434f8431111d025e0008025013a00bc29d8089196e0624067824f0e42034c09786b700d610941308c7301b6025c24f800702820e8c499839a80d70094044800100d62f9a04ec4a500f30004017853b004a022465b812f0d3216bc16280f7035201065118b46804b000402080011636049c03c8001004a02745678bb7175e10942298c7301e630146b440a9816a02c204ec001004a02a403cc00100f200bc095809d0a7605940698d4b175d0276072862f096e027421c85890c3904ae09380010a76113c0fd412780020c5c03cc001008201e409340b7875a0bfa03cc0b700f102762fa84350b95023e1d6809280f301e4047812b01a600040128baf159e2ec45d98c73013a3014576412b8002023c0128079196e2ebc5678bb1176602745768c050606339a047c08f000201e45d78d4b1759023e29d812b0002023c012412b800201e406f8baf176e352c1e28bac8153274c06483b280f30cc400080df005e009403c80d3025e110456788c5176101e605a88b9087601e405483ed095a172c1f38461054d049e0008b1a81ef000454840cf830e033c07b411b84f2046a08bc36f14f903e625280b2816307d468f80b0819f17dc51a40b78002010204ec32103e6027205ac1c311b502a61d783ef012501ae5f481bf154500be000802f16360104044806b1a9e1c840fd8b1c80d700bc0008b1b00822c943908b1d00d62c7c0c88c73186602da035c721163a022459080cf165215541bb402f800200bc020808900d61c8407c811702be02a45e98bc117962f642a98168815302a405a85270e1631cc2bd8c9318660df426940a984ae32cc0548bba822f03e4000802f008202240358721080a11a44d880c507461524080842d012e0d8464984410591040665986f319e503e6000802f008201ac39080cf01f22f04005cbcb18e6318c2bd800716a20df40058a9a81f300bc03580f90002010406781010e42033c0af853b022e31cc619842e822f03b45e641018a76040435a81170af5040654a8bcd09ee0a041f240f9800200bc020806b0e42033c0af8bbb0a76308c5e1406b800200bc02080890e4202b40af80f900d612040b48bca80d700bc000804101121c8405680f902be02d41c5857b020231cc1be8c33152e01ac54f40f9978a2f045de806b177500be00080f9176600bc000808917622ed4338844101ea04163908bac805f03e40008bb5004a00bc1988baf02562ebc1048cb7020900be000802501f22ed4227802f175e049c2138169175900be000802f175a10b404b80fb8746261207cc0010b0203ec5d780f90e422eb435a84d081f3000407d8baf01f22ed4099812b0412023e077808e826700045da80fb175e03e4093812b87fe2eb2093cbaf0412037c082c9d305bd03ee00080fb024e1c845d68105019f297c25b80ce820b037c0fd40fb800203e45da802f175a14ec5db813513a62d1a017c001005d03e60008bb5004a2a44093872117622eb427b842d0b5232745dc83c9073a0e841d1849f096e30f45d740d380022eb2067c5990741023e4e9828f1a12335425e83af076a0f4c18583870126023c24a86590187001405d8212816b10b42a240a98e0e09dc0ba82cb093e1a4c1a740a38de62a02000c0910001021e0618086812b0554061801f0eea02c2043c25f051500fe5e68bbb06f6078a00fc2dd05261c5a007c2f10ce60daa000c001046e003c04a8087003e077c028815f007e02340f080a90145021e00f8089010e00fc0468051012a057c00780a382d2025401f83aa810f014401f808d012a04bc0af800f181e1d6c2208087160a2d245a88cab15010256390801e81030c84570401f801e014401f808102ae057c00f8095054a01b40d68c0503ca010c43d84e6812b05a40638c0508320b5a00fc01f16522c74591855702d1007e00f82a50976026200fc169012a007c17781e10ac62f0a00fcad1177e2a4c5778419003d02560b482288103003c01f8051011a02040af8095046e078405180a9980a31cc22a8b5681470784131841903d61154231409580a2003c01f808d0102057c22482ef03c22ef45e08bc51786115405a84a11691020601f808d001e025404083030152028c4e98b548153274c5a840a3807e023404a8081025e003c1818237084e339c60280f9049e033c05a8436812b00fc046800f164a2ca45908b2304320c0c5708c0f16090206063800f007e020421380948103003c07c824f007e02540408a9f17ae2f740998b5505aa3034095409581a62a6a00fc451003e0412040c0cf016a2a5c5e88133169a303415e8af2801f003c0448095001f014401f8d2d179e003c0ab815f0a8a2eea007c05115a62f1c007815f01022eea007c051163e2f245e58bc70b5208dc66d8699043203ec578800f180a2d2c67d8a94807f00fc3908127014602a45948b1d164216a42aa84f70ad229fc0f58b04820304040b4848113160212080c487045102a6051803f024e1c84028815f0a7602a40b486b5014902a624382ef1785028e01f8127012b1c84028815f17760e2c2a2403f818e00fa041c23719b500fe0288083007e02545928b291576028c590853b164e114c26b815f0a6a2c72051c555083616a458e8c530eb60d144e98b04812b) (q (ReplayFast.packedGroup 6 0x69c3aa875317f21eec372818f127e2eb40bd827902de2d2202cc1a702160a143dd8b5708f22eb201fc059001714ec012800b00b60dec0d38bcd007e018c663824b0dcd018e0d3824f06921bdc106894104f22ebc5ac824880b700940008b690017018c01280010a762dc4012800b06f609cc20f80730dda1e2c02d406398e60094000800b0a7a114c1bd81290f2a1cf43a1841f0dca19ac389821f00b6018c127892d017d018e00085cf0bde178413c828104922d9202dccc7034e332202cc02500022d9a025c3d704d90096012853d170214f429d8b8b0d6a2c42020c53b0a7a2e2a012c53d1705002e29d853d0016000447c802500822c5c58a8b1919be123c39b40418a7a14ec0058025000223e40208ba714da2e72020c53d0a76002c012800111f201045cf85f106f603d403187350e6e2fec34086931416152c2a8879d0b7a2cfc2ad81a3049e095c5cd8181172207740ec808705c22842020c53d0a76002c012800111f2000429d853d19be1cdc3ac8d451715009600088f9172a2e5c5898b930be224e422987550ea607845fd87a90cda1eac3d685df0f3a16442de8a8704f2093c5c7860500b2091c5cc8187030a0b741a3400b8096010402d800b00ce0194012807080cf002c216853b0a7a01945be80ed017d019612c842d14c5016e29d805b166e2ccc2298c8f0a69016e29d805b161a2cd40d385f106f60d342a88457160e1e341278115189e09d4508405b8a76108c2bc84230a76069c02d8a63190a112c1278255161209e45088b2c80b7069c1bd805a80972c745e080410a76012c5bc8bed02be03c2025c53b0a7a012c5bd82c7017d012e29d82590a0e109c0d380f112f20be45f786eb0dca1a4c0b9860b0b85010629d853d11f201045b08b95172e2c4c5c9825901fd010629e853b008214f429d88f900962e9c35a8b9c809714ec29e804b173e067c2f88259134203d2025c53b0a7a0dec5228b8a80832c5c58a8a65163100be3c6854e804b108c6b2402398a61d6c27240158002062405f4001802a008c017800106920c3a00ac0ad004600540254001804a02240008b1b01be0dec0b181b4805f07ec011c015004a008c01780410e422f0c1978331177501063908486805f00940118721002a08e45e14023804a00040824015802a00bc29d8025011201045908b2300ca2c7c06b8ae1180a008c1594065804a02240178b2100022c6c29d8b230b5e0cc40378b1d03a62b82020c53b002a0094044818900ce0104390833100ca01e46318c73084a30cc649816880cb2bc45dd8bc717920fec0a3404180ce019429d8015004a0224046806b012e010403c810b17f60dec18a8063084a2bc204bc025011202343798b4f1a4a30ca035c02f0a760094044808d00ce01942d7806b0de601e40858bfb06f60c5420a837480f3009404483aa80d7009401785af080a14ec044808d177e01ac1fe406780ca00bc29d8025002a02d403c84e90bea0ac40334079805e00940118c050112023403786f313a6015a037c025011200bc0468023180a02d420284a501f2068c035810102161bcc3408193169901ae0128089011a1bcc68c40678b9e09ac04f833d0ca212f416c862280cb005429d8025011200045d88bb300ca2bb40a1837906f607dc5d64065804a022401780011762168405a8c0500462eb46398baf01f2068c0c989e90f1a0f246278a67182d008e1dc8c3f087e059c1b44015804a005429d808916422c8c0df8a7e802b009429d801500460cc4390808900ca06a403384bb19660e92033c07917750106390802480470104017853b004a022404680150312019c0d4806b0a52098c097817305ca1a6433583850866008c1a8842500de0fac580406b8112033c127853b011a30fc0fb8407083e0e4c20081d502821332033c025011214ec00a806594f62a6406b8a96808300bc0c480250112033c134826b012e05ac04e8040802b00bc00a802509d2019429d808900ce06a403583850af601e65e384a9179101ae01287210a7601aa033c0250a76022403384d303f5019e01287211525019625b8310802b00bc01281890112033c0328721049e14ec046801500ce06a403c843302e610943358bc703262f2203cc02500d702240fc8bbc80cf14ec0128089011a175454986f3025e314c35b844101aa0e0c1bd8297029e0dcc03184ed07ba109421589c708b501962528041831200bc0128089019e025c474853b0b5609a408f85af071e01040d4838111c6223c0898065169e12a45a6406596ba16845ad4041804a022429d808d0146005600a80250e42034c00082a31521005603c8041000214ec0128089196e02c400a838101a615b40354015805e14ec0208079004a062404480cf04d2019c135816b049e0ee461f81f7080e107c46f8393141210041cd8065025a04c40a08015053e0424226806b195a102a058c0250112000408b4067804a0cf40eb84110462019c1d183b901a600040128089196e0b141ad4079866200bc01280890312033c1358269012e05ac03c809d938a1194062829f09220cac6c6409784d20cf40eb8411046202740334041804a00040c480970786060c0d181c7044a08c403382e907460ee406982c501ee0d7439a866f0081027625c80c906220ab204bc02f004a00040eb809d012e1c8427480d30bea036c07b80b10b9e) (ReplayFast.packedGroup 6 0x88c390820b19660ca418d8c730c4612dc2934029849e001c13c82b917e61c5427d852713620314012c05f1949008e0dd87f9001a001c3fe8185048609140d081190631004600f801d002214f42698023068200b40dd822d11ba07ac4228183030a090c0598c810341008e00e853f003a14f400f81250662149c65b818b1a9e1ad4659872101de12f466a870505560f2402e8c92803f00740c5801d0a7a007c00e80230132014c00e801f0046026429f8029004a0edc15f836d0b0e084420f837907260fcc1cc849f00622a7453d8103152900c655987911561009600e801f004614fc0124029803a007c011853f04122a7454d8a93152200c4252837b028a2a02012c0ad0061008e044800d03761ff44bd818500460fdc1db80bd047e0db40f485c913cd008e01180ad03761e0c054853f12f600340448029004a06841018327094e07a40368161023a043c233851b0782110c2bb85ca805300340148c0500a601b2014cca503d2048c3224023837606143fe8089004606ec006827105860ae4512803708da3352011c0ad037606143fe808900da237410e8270803f0074116801f006a00e404c80230ff20614148815700520934469806c807314f400e4035803e00740dd853d013100c654e8a9b152a2994549401f803a14fc11680890a7a00c401c81b7003e047c01d8c6718ca097413380cb041227842fd8807088e0e3c319849d06c600d201dc1b703ea06e431a89e0803f007c3988c2505e606e201cc01d045a00e400f83e880730074018853d045a022401c83e8806b2a645398035150100e600e8c65000a032c1048d9104062a6402b8a73006b2a541e88a7a806308b4044800d037625ec01180951b2209bc652857708da0e72012c325053a07d2011c22d03ea25ea00ec023150a002400e8b850aaa0cc45c6401d81f600745c08025195e256a012c02515ce00745c08517009d009600e8b8112ce0f5c1cb84b91705007600e8b8307ee2e142aa808b1719008e5428b871a62154c5c2802317020afc01e40239a62008c1988b82804731cc2028359170e154c5c28d3105a6301457383cb14d50076202800880330b34128823c801314ec005801d0012006400a8025079a094c28381a7060205ec3768023014900960048015004a0074229800100e21eec3aa840f093e259a012c009000213ba00ac009002a0024283801d001614ec3908025006200d41318209014900d6283828d15f2031c0f88479076e0292018c1a70a0e135c27d84ff00761bb437b817b0136083449f824f04f228445a64025976e13fc26b80de803314ec59380090016007400080771652135c6a484fe8013007400c8009008214f427f8555051e2e32004c53b0a7a002458c800900160074390853d004a145c0e240258a7a2b7a004c01900161c84004853d003a14ec0128031038a145c573403195d22b2c2968a8c804b002400e80190016010429e83c50aaa273c27d80310126107c1d682b5007e2ea200cc53d00322e12004c0090a7a2d7a00cc01d001614ec29e83b703e2135c3908acb15d2003e021805480130094005801d0a7614f439080090062273c1968209001e03841da83ed133a02dc00c80350072096c22980fd15962eac1108ae8807300e454684cf175500e601c8a8b099e2ea201cc5f1131226b41c08627151d00d65448ba317420e042298148803314f40058209004a00c44e7832d076a03844ce80b7003a14ec004872106f2006424f896707420f2401c845306e200d43a18bfb043e042c0258ba1174a183c2ef404b8aaa2bac02181bc80732a345d181ff1755006629d853d1716009400e853b001600c44e78209065a0ed4070899d016e0de462284990a7a003c004872108a60aa401c8a8917422d0423f85f101fa227c05c801910fd00e62aa8b8c806b29c456684cf159100260058009012600c61e984b507410026005800900b210f401880e1073900c6005800900b202d439080250a3e00c40c3852304d606c4175816b027e19546c3831b064e12d409d40318a3e002c29d8009016a0a9c02c8721004a082451a8ce304d632042ce84fd07410026012800b00120edc1088d77057608bc2c9804a80130fe4012853b083e002c390800f0a4a002402d8039030a060c42282eb19c600c42c7859d07ae0d5c01a82e3048a04e2018c33b067a00c201cc00b0e42002402d853b001e107c0e081c312420444018c01d0a7614f408682f304e205ac122831f063a167414383c904b625c2004c00b0a4a14f4012801d0a76107c39080ef0072166c02583a1093e274c12d84090eb205d45c480850062002406f8d03171500c60188c350426001409b404b888a066463b83988073002c39080ef004a007429d841f0a7a0cb419b80e1092a19640258967074202ec1e480390a662d145a18b0308520cca025c00b0e4214ec1ab8d87103e012c061813680b7190c0c180eb030d01661e783d3011d009600580250a7a1c84563403f897a335468485950b3233a2012c01d001614ec29e8025051e2b9a012c043038a2e2a00ec53d170600940d3801d0a76002c3908bcd175e2b4c04184af00862bc460280fd152a32e45a5401d8a760072012c00116d1002e012800b17750096005802500b200fc2838bc480b300fc301853b004a002c5e18059014e016c229840f093e259c4a7815880b7))) (q (q (ReplayFast.packedGroup 6 0xee0568177005a001c0104031990e00860568177005a00140108a9513a62d2c58f802900062eba014c0ad02ee00b43788004804302b401b86ef02ee00b400281a5009e15bc13c824f024213ac5d7401f95aa010c579401d815a05dc016800515760134590401b815a05dc0168005159e2a440268bb08013020455d4007800a2c740038a9313a6014c5a4400780a200745d64005800a001c0048b10800b00145c28007001f00ec017875917f61392004cd4b1701001e0568b82800b02b40078b81000e00845c38b8303ee0de424683a7167a1c140024007815a00845c3800f17022e0c2ac817719ba01645bf801b00122e34588801f002e00ec0be86bf043e093c090827906ca2e2c14d8b3d007a1154003401b8ab2337400d400f815a003c59e89d3150a2e0c1be857b1621003e0568b83190e2c42004c00900ea02b401f802d0052003c018403f80120592018c0d900b1006e00d8b88804b007453f401b803e1904588400580362b9a001c00500050076002804a802700143d84011800a2372006c0051809002611a8008800b00140298048800f034407440058192031c5d78b1f0092001c13f8055000a2da2003c005033e001c01f8b14800b001c0008b15018e2e440028012800f001c0168189018e2ebc0028b1e800f14fc0168049018e001c3cd824f17762f340a88bae800f2f340248459001a015c555400580122e0c02480dd0e4208240038783000a2a541c080110391001e104804901ba0074012853f000e2a5200ec209003a19ac01d86930e42012406e8bcb00be2f3c6788bc9000a16841328a95034600c201fccdb007e05dc0168b82807f094c024827f007d012606080c90091017e1a5834303ce0f0a002c7fd000a25ec0dd80cc80ab094c01f40258e42031c3cd897b05f60cb4002807f004901260248b4b00aa2d4a024c0490a7e2cf2024c0011672017c67a81a70091017e0638b4680bb14040048b6c80b7145c005403d88aa00f2012c06112f606ec3c1802480b3337400f8d7302f9000e001847880af000c10d4055800613fa029c0030ad10146001845c809f000c249404d800611da025c00308e1012600183008083000c38d403f8006229201ec00303c100ee00181748073000c18140378006066a01ac00305ad00ce0018d0a80630e042a7402f8006042a015c0030789007e372801d800605ca00bc003025d005600181fa8023116414182f4801b000c0a7400b8006098a003cbcb003e2f32001c00b0006003400382090a7a0a9403d8011002a34b2001c00d000e16541988cd507920a8c001800d16922eec169853280170074006800b0412005a00ec01d001634c4001800d167a00bc28b8ae707ae259c4de8727093e2e040158b82805f002c006895b077e253c1e48985093e27bc5c1402b8016000c0038d611679005e0178b80802b10940154013855e2e0a001c0031a12003425e88471a1a335419880c10e0a02bc0ad800907b1000e0188007035e000c0e58007006205e43768015001a004c27b820915dd004e00181cb000e00c40bc86ed0026062c006801709ee08245c04017802e003401a83bf006500d60068003039600c4104800702f21b9c5fc86ed0d4619bc5fd803507461dc40348ad0806b005c019c9850011005e00a8031000e004c0c58003039600340f28d310f921b9c5fd866f17f201a410482a4802b004c0c580171a62001c00a80318026062c03880170a8d00560d2800303961f243738bf9031a07b45fd811b12d5000e009800d004201d400189bd076e22642d1857d09560fd4108816c8007004c00180270042001c0c5801d1a620a940d2801509ee0df469686ed0dee1e2c404802b0f9215bc0c7818d0842083c13e81070aa100860568008803b003400785950041005603d80068007000c0098029089e01446968417001a005415283b70b46004400e819702b9005600980290006001c22780511a5a0df42bd80108007000c02880148007004c00b80710a7a2dfc29d8007034a00345768bb700062b3c4ad8209079201345d64003800e02840218003175a01ec1be8baf099223aa001c00d076e15f42cf8002802f0034003801700fa03f2014c00f066202440168b7e8027004c014402f8646001a015c505000d00a60068001000e005c0448209005203f45c08ae70a2e0c8a010c021000d00a6006800700020824698802185462e02001c0070702000c017400d800e00841c0800d005200040d48207052a00c4052802b03c6037c67380510716114c0a540318a760232014cb8d0aaa2e12010c0210052004e00984ca80530cc40078b850aa600245c3402186620082011c28d15f10086048800f000e00246498527196e0e0422a8c6d0e7a19ac0118c9318da1d0c35e873d0d222fec622849f08aa001c00b8d4f18fa044c511830d037a32cc01080e7034609e4390832d076a273c0778185029a0e8426c833f0d3e01240714023800e0e0403a802d035e05fc2ae8b84803f0e040a2401d91320edc0194007800e002e005800f800201da005c00b02a6003a005c00b001234b2005c00f06b2002c6a580119646155c594400f815a003c00482a4801f00240468d2d017a02ac0f2800f0359001e00e801f000e003629e808c800f007429e801d0022018400f84d3001a06ec0118cb7000e14fc3fe897b030a049401481a11902) (ReplayFast.packedGroup 3 0xb400280210006006401a8037002e007c3778009003a006c1298051039900764e98039004a2d1a007c00f00410036010800f015a00340bb802d000a000c00c801d0036094c013803700a21bbc0e64027815a00340bb802d000a000c00e80190036014454b4025801600a4214401d8032007453f4003815a05dc01680030009006639080190042352c01d4019963a02b4018804702ee00b40028507004e009401b802f0d361bbc62786d517f62ca44fa8b05163600644e9803314fe013c3e4856504f609f4107865d00d20112012c0ad006205dc0168005160a274c0124031807a00c406e80ad032100f658e80318062)) (q (ReplayFast.packedGroup 2 0x445784007815a00143908bba800b00140018b6700022e04009800515260e04002800316ce00045c08041060d0016002800700120004573872100b5002629f802b0e42008c0054005800e000400887050009001e056800300b9001601c8b3c800702b40bb802d0006008400a8006800702b4007800d02ee) (ReplayFast.packedGroup 0 0x2a02b4002800715a6005c056800500062da40008b830642))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25638 : (runProg 6 (evenMask 217) (s25638,get4 s25638 0) p25638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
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
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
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
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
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
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u37 := (R u101 Z1871 101)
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
  have good : Claims4 f s25638 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4213,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1184,(R (R Z6245 u21 21) u85 85),Z1184,Z1184⟩,(R u112 Z2074 112),(R Z3104 u116 116)⟩,⟨⟨(R Z321 u3 3),Z4900,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1375,(R (R Z6767 u21 21) u85 85),Z1375,Z1375⟩,(R u48 Z2255 48),Z3327⟩,⟨⟨Z557,Z5432,Z557,Z557⟩,⟨(R u96 Z1559 96),Z7154,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2432 112),Z3528⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5724,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u52 (R u35 Z1828 35) 52),(R (R Z7568 u21 21) u85 85),(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,Z2787,Z3771⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4381,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),(R (R Z6402 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2138,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z354,Z5053,Z354,Z354⟩,⟨Z1407,Z6829,Z1407,Z1407⟩,Z2307,Z3375⟩,⟨⟨(R Z613 u74 74),Z5480,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1603 96),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2475 112),Z3596⟩,⟨⟨(R Z983 u81 81),Z5827,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z7624,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,(R u52 Z2841 52),Z3843⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4605,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1281,(R (R Z6465 u21 21) u85 85),Z1281,Z1281⟩,Z2183,Z3207⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5309,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1450 96),(R Z6916 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2350 48),Z3430⟩,⟨⟨Z671,Z5550,Z671,Z671⟩,⟨(R u96 Z1647 96),Z7327,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R u115 (R Z2626 u99 99) 115) u116 116),Z3645⟩,⟨⟨Z1027,(R (R Z5982 u21 21) u85 85),Z1027,Z1027⟩,⟨Z1962,(R (R Z7649 u21 21) u85 85),Z1962,Z1962⟩,(R (R Z2970 u50 50) u57 57),Z3874⟩⟩,⟨⟨⟨Z293,Z4725,Z293,Z293⟩,⟨Z1337,(R (R Z6492 u21 21) u85 85),Z1337,Z1337⟩,Z2227,Z3264⟩,⟨⟨Z519,Z5377,Z519,Z519⟩,⟨(R u77 Z1511 77),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u112 Z2390 112),Z3465⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5649,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7491,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2743,Z3710⟩,⟨⟨(R Z1142 u85 85),Z6108,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2038 48),(R (R Z7686 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3023 u51 51) u57 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4249,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u85 85),Z6252,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R (R Z2105 u9 9) u33 33),Z3109⟩,⟨⟨Z333,Z4913,Z333,Z333⟩,⟨Z1388,Z6813,Z1388,Z1388⟩,(R u112 Z2269 112),Z3335⟩,⟨⟨Z561,Z5436,Z561,Z561⟩,⟨(R u32 Z1573 32),(R Z7186 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2436 112),Z3536⟩,⟨⟨Z936,Z5776,Z936,Z936⟩,⟨Z1859,(R (R Z7575 u21 21) u85 85),Z1859,Z1859⟩,Z2807,Z3794⟩⟩,⟨⟨⟨Z173,Z4417,Z173,Z173⟩,⟨(R u96 Z1236 96),Z6436,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2151,Z3164⟩,⟨⟨Z365,Z5132,Z365,Z365⟩,⟨Z1413,Z6837,Z1413,Z1413⟩,(R u101 Z2329 101),Z3393⟩,⟨⟨(R u77 Z645 77),Z5499,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1607 96),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2479 112),Z3616⟩,⟨⟨(R u52 Z999 52),Z5857,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1948 u37 37),Z7631,(R Z1948 u37 37),(R Z1948 u37 37)⟩,(R Z2887 u116 116),Z3852⟩⟩,⟨⟨⟨Z249,Z4637,Z249,Z249⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z6474 u21 21) u85 85),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R Z2187 u74 74),Z3234⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5334,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1458 96),Z6966,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2361 48),Z3437⟩,⟨⟨Z697,Z5563,Z697,Z697⟩,⟨(R u96 Z1651 96),(R (R Z7333 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u52 Z2648 52),Z3672⟩,⟨⟨(R Z1041 u116 116),Z6004,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1977,(R (R Z7669 u21 21) u85 85),Z1977,Z1977⟩,Z2991,Z3881⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4802,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1348,Z6560,Z1348,Z1348⟩,(R Z2237 u99 99),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5391,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z7105,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2404 48),Z3491⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5669,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7505 u21 21) u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2750,Z3739⟩,⟨⟨(R Z1146 u85 85),(R (R Z6124 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2045 48),Z7714,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3044,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4285,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1206 32),Z6284,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2110,Z3121⟩,⟨⟨Z344,Z4953,Z344,Z344⟩,⟨Z1397,(R (R Z6818 u21 21) u85 85),Z1397,Z1397⟩,(R u112 Z2279 112),Z3351⟩,⟨⟨Z565,Z5440,Z565,Z565⟩,⟨(R u32 Z1578 32),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2459 48),Z3555⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5787,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1868 u99 99) u116 116),Z7581,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u115 Z2818 115),Z3813⟩⟩,⟨⟨⟨Z185,Z4489,Z185,Z185⟩,⟨(R u96 Z1244 96),(R (R Z6449 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2162,Z3191⟩,⟨⟨Z379,Z5189,Z379,Z379⟩,⟨(R u32 Z1426 32),Z6865,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u77 Z2334 77),Z3412⟩,⟨⟨(R u77 Z651 77),Z5524,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1638 32),(R Z7274 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2484 112),Z3620⟩,⟨⟨(R u52 Z1008 52),Z5870,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1953 101),(R (R Z7638 u21 21) u85 85),(R u101 Z1953 101),(R u101 Z1953 101)⟩,(R Z2892 u116 116),Z3859⟩⟩,⟨⟨⟨Z262,Z4661,Z262,Z262⟩,⟨Z1312,(R (R Z6480 u21 21) u85 85),Z1312,Z1312⟩,Z2199,Z3250⟩,⟨⟨Z475,Z5338,Z475,Z475⟩,⟨(R Z1489 u13 13),(R (R Z6972 u21 21) u85 85),(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u112 Z2375 112),Z3454⟩,⟨⟨(R Z746 u13 13),Z5574,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1655 96),(R (R Z7340 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u52 (R (R Z2652 u50 50) u51 51) 52),Z3688⟩,⟨⟨(R Z1116 u21 21),(R Z6035 u74 74),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u101 Z2007 101),(R (R Z7678 u21 21) u85 85),(R u101 Z2007 101),(R u101 Z2007 101)⟩,(R (R Z2997 u114 114) u121 121),Z3973⟩⟩,⟨⟨⟨Z304,Z4809,Z304,Z304⟩,⟨(R Z1356 u74 74),Z6718,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R Z2241 u99 99),Z3317⟩,⟨⟨Z542,Z5409,Z542,Z542⟩,⟨(R u32 Z1535 32),(R (R Z7111 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2408 48),Z3498⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),(R (R Z7510 u21 21) u85 85),(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,(R Z2757 u50 50),Z3759⟩,⟨⟨Z1158,(R (R (R Z6185 u21 21) u74 74) u85 85),Z1158,Z1158⟩,(R u112 Z2058 112),(R u52 Z3054 52),Z4105⟩⟩⟩,⟨⟨⟨⟨Z158,Z4309,Z158,Z158⟩,⟨(R u32 Z1215 32),(R (R Z6353 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2133 u97 97) u121 121),Z3141⟩,⟨⟨(R Z349 u69 69),Z5015,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1401,(R (R Z6825 u21 21) u85 85),Z1401,Z1401⟩,(R u112 Z2286 112),Z3357⟩,⟨⟨Z590,Z5467,Z590,Z590⟩,⟨(R u96 Z1599 96),(R Z7225 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2471 48),Z3564⟩,⟨⟨(R u115 Z971 115),Z5815,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z7596,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,(R u115 Z2830 115),Z3825⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4557,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1255,(R (R Z6453 u21 21) u85 85),Z1255,Z1255⟩,Z2168,Z3202⟩,⟨⟨Z401,Z5252,Z401,Z401⟩,⟨(R u96 Z1440 96),(R (R Z6889 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u101 (R u77 Z2339 77) 101),Z3420⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5543,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1643 96),(R (R Z7308 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3639⟩,⟨⟨Z1017,Z5956,Z1017,Z1017⟩,⟨(R u101 Z1957 101),(R (R Z7642 u21 21) u85 85),(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z2962,Z3866⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4709,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1327,(R (R Z6486 u21 21) u85 85),Z1327,Z1327⟩,(R u35 Z2209 35),Z3259⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5359,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u77 Z1502 77),(R (R Z6979 u21 21) u85 85),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u112 Z2386 112),Z3460⟩,⟨⟨(R u77 Z761 77),Z5585,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1712,Z7346,Z1712,Z1712⟩,Z2734,Z3703⟩,⟨⟨Z1134,(R (R Z6056 u21 21) u85 85),Z1134,Z1134⟩,⟨(R Z2028 u99 99),(R (R Z7682 u21 21) u85 85),(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z3006,Z4017⟩⟩,⟨⟨⟨Z314,Z4848,Z314,Z314⟩,⟨Z1360,Z6732,Z1360,Z1360⟩,(R u48 Z2248 48),Z3321⟩,⟨⟨Z550,Z5415,Z550,Z550⟩,⟨(R u96 Z1549 96),(R (R Z7116 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2428 112),Z3506⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5702,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1818,Z7524,Z1818,Z1818⟩,(R (R Z2781 u114 114) u117 117),Z3764⟩,⟨⟨(R Z1172 u21 21),(R Z6207 u74 74),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u112 Z2067 112),(R Z3099 u116 116),Z4173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z4229,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1191,(R (R Z6246 u21 21) u85 85),Z1191,Z1191⟩,(R u112 Z2076 112),Z3105⟩,⟨⟨(R Z322 u3 3),Z4904,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1376,(R (R Z6794 u21 21) u85 85),Z1376,Z1376⟩,(R u48 Z2259 48),Z3328⟩,⟨⟨Z558,Z5433,Z558,Z558⟩,⟨(R u96 Z1560 96),(R Z7175 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2433 112),Z3531⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5749,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u52 Z1832 52),(R (R Z7571 u21 21) u85 85),(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z2795,Z3773⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4389,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),(R (R Z6404 u21 21) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2144,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z356,Z5061,Z356,Z356⟩,⟨Z1408,Z6832,Z1408,Z1408⟩,(R Z2318 u13 13),Z3378⟩,⟨⟨(R Z614 u74 74),Z5483,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1604 96),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2476 112),Z3613⟩,⟨⟨Z989,Z5834,Z989,Z989⟩,⟨Z1924,Z7625,Z1924,Z1924⟩,(R u52 Z2847 52),Z3847⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4609,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1283,(R (R Z6466 u21 21) u85 85),Z1283,Z1283⟩,(R Z2184 u74 74),Z3208⟩,⟨⟨(R u65 Z446 65),Z5314,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1451 96),(R (R Z6920 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2351 48),Z3433⟩,⟨⟨(R Z692 u13 13),Z5558,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1648 96),Z7329,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u52 Z2645 52),Z3647⟩,⟨⟨Z1029,(R (R Z5983 u21 21) u85 85),Z1029,Z1029⟩,⟨Z1963,(R (R Z7650 u21 21) u85 85),Z1963,Z1963⟩,(R (R Z2971 u50 50) u57 57),Z3875⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4733,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1338,Z6524,Z1338,Z1338⟩,Z2228,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z522,Z5378,Z522,Z522⟩,⟨(R Z1514 u85 85),(R (R Z7056 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,Z2401,Z3467⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5657,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z7494,Z1749,Z1749⟩,Z2744,Z3719⟩,⟨⟨(R Z1143 u85 85),Z6120,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2039 48),(R (R Z7687 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3025 u51 51) u57 57),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4257,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u85 85),Z6268,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3113⟩,⟨⟨Z334,Z4915,Z334,Z334⟩,⟨Z1389,Z6815,Z1389,Z1389⟩,(R u112 Z2273 112),Z3337⟩,⟨⟨Z562,Z5437,Z562,Z562⟩,⟨(R u32 Z1574 32),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2437 112),Z3539⟩,⟨⟨Z941,Z5780,Z941,Z941⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z7576 u21 21) u85 85),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R Z2808 u51 51),Z3799⟩⟩,⟨⟨⟨Z174,Z4445,Z174,Z174⟩,⟨(R u96 Z1238 96),Z6440,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2154,Z3181⟩,⟨⟨Z366,Z5137,Z366,Z366⟩,⟨(R u32 Z1418 32),Z6841,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u101 (R u77 Z2330 77) 101),Z3394⟩,⟨⟨(R u77 Z647 77),Z5503,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1608 96),(R Z7241 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2481 112),Z3617⟩,⟨⟨Z1001,Z5859,Z1001,Z1001⟩,⟨(R Z1949 u37 37),Z7632,(R Z1949 u37 37),(R Z1949 u37 37)⟩,(R Z2888 u116 116),Z3854⟩⟩,⟨⟨⟨Z255,Z4645,Z255,Z255⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z6476 u21 21) u85 85),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R Z2188 u74 74),Z3235⟩,⟨⟨(R u65 Z452 65),Z5335,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1466,Z6969,Z1466,Z1466⟩,(R u48 Z2362 48),Z3439⟩,⟨⟨(R Z723 u74 74),Z5564,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),(R (R Z7336 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u52 (R (R Z2649 u50 50) u51 51) 52),Z3675⟩,⟨⟨Z1095,Z6012,Z1095,Z1095⟩,⟨(R u35 Z1996 35),(R (R Z7670 u21 21) u85 85),(R u35 Z1996 35),(R u35 Z1996 35)⟩,(R (R Z2993 u114 114) u121 121),Z3882⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4803,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1351,Z6640,Z1351,Z1351⟩,Z2238,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5404,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z7106,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2405 48),Z3493⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5671,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7507 u21 21) u85 85),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2754,Z3741⟩,⟨⟨Z1147,Z6156,Z1147,Z1147⟩,⟨(R u48 Z2047 48),Z7728,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u115 Z3045 115),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4289,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1209 32),Z6286,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2113,Z3125⟩,⟨⟨Z346,Z4959,Z346,Z346⟩,⟨Z1398,(R (R Z6819 u21 21) u85 85),Z1398,Z1398⟩,(R u112 Z2280 112),Z3352⟩,⟨⟨Z567,Z5442,Z567,Z567⟩,⟨(R u32 Z1580 32),(R Z7217 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2460 48),Z3559⟩,⟨⟨Z967,Z5801,Z967,Z967⟩,⟨(R (R Z1869 u99 99) u116 116),Z7590,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u115 Z2819 115),Z3821⟩⟩,⟨⟨⟨Z186,Z4497,Z186,Z186⟩,⟨(R u96 Z1245 96),(R (R Z6450 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2164,Z3192⟩,⟨⟨Z380,Z5209,Z380,Z380⟩,⟨(R u32 Z1430 32),Z6879,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u101 Z2335 101),Z3413⟩,⟨⟨(R u77 Z657 77),Z5526,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u32 Z1639 32),(R Z7275 u74 74),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u112 Z2485 112),Z3632⟩,⟨⟨(R u52 Z1009 52),Z5871,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1954 101),(R (R Z7639 u21 21) u85 85),(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z2946,Z3860⟩⟩,⟨⟨⟨Z263,Z4677,Z263,Z263⟩,⟨Z1315,(R (R Z6481 u21 21) u85 85),Z1315,Z1315⟩,(R u35 Z2203 35),Z3252⟩,⟨⟨Z478,Z5339,Z478,Z478⟩,⟨(R (R Z1490 u13 13) u21 21),(R (R Z6975 u21 21) u85 85),(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,(R u112 Z2376 112),Z3455⟩,⟨⟨(R Z747 u13 13),Z5576,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1656 96),(R (R Z7341 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u49 Z2682 49),Z3697⟩,⟨⟨(R Z1119 u21 21),Z6040,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 Z2017 101),(R (R Z7679 u21 21) u85 85),(R u101 Z2017 101),(R u101 Z2017 101)⟩,(R Z2998 u114 114),Z3985⟩⟩,⟨⟨⟨Z308,Z4810,Z308,Z308⟩,⟨(R Z1357 u74 74),(R (R Z6719 u21 21) u85 85),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2242,Z3318⟩,⟨⟨Z544,Z5412,Z544,Z544⟩,⟨(R u96 Z1546 96),(R (R Z7113 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2409 48),Z3500⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5694,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R Z7511 u21 21) u85 85),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,(R Z2759 u50 50),Z3760⟩,⟨⟨Z1167,(R (R (R Z6186 u21 21) u74 74) u85 85),Z1167,Z1167⟩,(R u112 Z2061 112),Z3075,Z4109⟩⟩⟩,⟨⟨⟨⟨Z159,Z4333,Z159,Z159⟩,⟨(R u32 Z1216 32),(R (R Z6354 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2134 u97 97) u121 121),Z3147⟩,⟨⟨(R Z350 u69 69),Z5028,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1402,(R (R Z6826 u21 21) u85 85),Z1402,Z1402⟩,(R u112 Z2287 112),Z3359⟩,⟨⟨Z591,Z5468,Z591,Z591⟩,⟨(R u96 Z1600 96),(R (R (R Z7227 u21 21) u74 74) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2472 112),Z3566⟩,⟨⟨(R u115 Z972 115),Z5816,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z7613,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,(R u115 Z2832 115),Z3827⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4573,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R Z6454 u21 21) u85 85),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,Z2170,Z3203⟩,⟨⟨Z403,Z5254,Z403,Z403⟩,⟨(R u96 Z1444 96),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u77 Z2340 77),Z3424⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5545,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1644 96),Z7309,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u115 (R u113 Z2612 113) 115),Z3641⟩,⟨⟨Z1018,(R Z5964 u74 74),Z1018,Z1018⟩,⟨(R u101 Z1958 101),(R (R Z7645 u21 21) u85 85),(R u101 Z1958 101),(R u101 Z1958 101)⟩,Z2965,Z3868⟩⟩,⟨⟨⟨Z287,Z4713,Z287,Z287⟩,⟨Z1329,(R (R Z6488 u21 21) u85 85),Z1329,Z1329⟩,Z2212,Z3260⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5360,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u77 Z1504 77),(R (R Z6980 u21 21) u85 85),(R u77 Z1504 77),(R u77 Z1504 77)⟩,(R u112 Z2387 112),Z3462⟩,⟨⟨(R u77 Z763 77),Z5597,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1723,Z7357,Z1723,Z1723⟩,Z2736,Z3704⟩,⟨⟨Z1138,Z6063,Z1138,Z1138⟩,⟨Z2030,(R (R Z7683 u21 21) u85 85),Z2030,Z2030⟩,Z3009,Z4033⟩⟩,⟨⟨⟨Z315,Z4862,Z315,Z315⟩,⟨Z1362,(R (R Z6736 u21 21) u85 85),Z1362,Z1362⟩,(R u48 Z2249 48),Z3323⟩,⟨⟨Z551,Z5416,Z551,Z551⟩,⟨(R u96 Z1556 96),(R (R Z7117 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2429 112),Z3508⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5704,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u52 (R u35 Z1821 35) 52),Z7529,(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,(R (R Z2782 u114 114) u117 117),Z3765⟩,⟨⟨Z1173,(R Z6216 u74 74),Z1173,Z1173⟩,(R u112 Z2070 112),(R Z3100 u116 116),Z4177⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4237,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1194,(R (R Z6247 u21 21) u85 85),Z1194,Z1194⟩,Z2083,Z3107⟩,⟨⟨(R Z323 u3 3),Z4909,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1380,(R (R Z6806 u21 21) u85 85),Z1380,Z1380⟩,(R u48 Z2260 48),Z3331⟩,⟨⟨Z559,Z5434,Z559,Z559⟩,⟨(R u96 Z1561 96),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2434 112),Z3533⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5760,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u52 Z1834 52),(R (R Z7573 u21 21) u85 85),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2796,Z3774⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4405,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z6408,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2145,Z3158⟩,⟨⟨Z357,Z5067,Z357,Z357⟩,⟨Z1409,Z6834,Z1409,Z1409⟩,(R (R Z2319 u13 13) u37 37),Z3384⟩,⟨⟨Z616,Z5490,Z616,Z616⟩,⟨(R u96 Z1605 96),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2477 112),Z3614⟩,⟨⟨Z992,Z5840,Z992,Z992⟩,⟨Z1943,Z7626,Z1943,Z1943⟩,Z2864,Z3848⟩⟩,⟨⟨⟨(R (R (R Z218 u13 13) u21 21) u37 37),Z4613,(R (R (R Z218 u13 13) u21 21) u37 37),(R (R (R Z218 u13 13) u21 21) u37 37)⟩,⟨Z1286,(R (R Z6468 u21 21) u85 85),Z1286,Z1286⟩,(R Z2185 u74 74),Z3210⟩,⟨⟨(R u65 Z447 65),Z5330,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1452 96),(R (R Z6947 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2352 48),Z3434⟩,⟨⟨(R Z694 u13 13),Z5560,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1649 96),Z7330,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u52 Z2646 52),Z3649⟩,⟨⟨(R Z1037 u116 116),Z5992,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1969,(R (R Z7651 u21 21) u85 85),Z1969,Z1969⟩,Z2984,Z3877⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4758,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1340,Z6528,Z1340,Z1340⟩,Z2231,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z531,Z5381,Z531,Z531⟩,⟨Z1519,(R (R Z7083 u21 21) u85 85),Z1519,Z1519⟩,(R u48 Z2402 48),Z3488⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5666,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7501 u21 21) u85 85),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2748,Z3733⟩,⟨⟨(R Z1144 u85 85),(R (R Z6121 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2041 48),Z7693,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u115 Z3030 115),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4273,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,Z6276,Z1199,Z1199⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3115⟩,⟨⟨Z335,Z4933,Z335,Z335⟩,⟨Z1394,Z6816,Z1394,Z1394⟩,(R u112 Z2274 112),Z3339⟩,⟨⟨Z563,Z5438,Z563,Z563⟩,⟨(R u32 Z1575 32),(R Z7208 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2456 48),Z3543⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5785,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1866 u99 99),(R (R Z7577 u21 21) u85 85),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R Z2810 u51 51),Z3800⟩⟩,⟨⟨⟨Z177,Z4473,Z177,Z177⟩,⟨(R u96 Z1241 96),Z6444,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2156,Z3184⟩,⟨⟨Z377,Z5151,Z377,Z377⟩,⟨(R u32 Z1420 32),Z6844,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u101 Z2332 101),Z3395⟩,⟨⟨(R u77 Z648 77),Z5505,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1629 32),(R Z7246 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2482 112),Z3618⟩,⟨⟨Z1003,Z5860,Z1003,Z1003⟩,⟨Z1950,(R (R Z7633 u21 21) u85 85),Z1950,Z1950⟩,Z2890,Z3855⟩⟩,⟨⟨⟨Z257,Z4649,Z257,Z257⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z6477 u21 21) u85 85),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,Z2189,Z3236⟩,⟨⟨Z471,Z5336,Z471,Z471⟩,⟨Z1473,Z6970,Z1473,Z1473⟩,(R u48 Z2363 48),Z3451⟩,⟨⟨Z724,Z5565,Z724,Z724⟩,⟨(R u96 Z1653 96),(R (R Z7338 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u52 (R (R Z2650 u50 50) u51 51) 52),Z3677⟩,⟨⟨Z1114,Z6016,Z1114,Z1114⟩,⟨(R Z2001 u37 37),(R (R Z7671 u21 21) u85 85),(R Z2001 u37 37),(R Z2001 u37 37)⟩,(R (R Z2994 u114 114) u121 121),Z3885⟩⟩,⟨⟨⟨Z300,Z4807,Z300,Z300⟩,⟨(R Z1354 u74 74),Z6644,(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R Z2239 u99 99),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z539,Z5405,Z539,Z539⟩,⟨(R u32 Z1532 32),(R (R Z7107 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2406 48),Z3495⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5679,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7508 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R Z2755 u50 50),Z3756⟩,⟨⟨Z1148,(R Z6182 u74 74),Z1148,Z1148⟩,⟨(R u48 Z2048 48),Z7752,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3048 u121 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R Z139 u99 99),Z4297,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u32 Z1210 32),Z6288,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2130 u97 97) u121 121),(R Z3130 u57 57)⟩,⟨⟨(R Z347 u69 69),Z4998,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1399,(R (R Z6822 u21 21) u85 85),Z1399,Z1399⟩,(R u112 Z2281 112),Z3353⟩,⟨⟨Z581,Z5453,Z581,Z581⟩,⟨(R u32 Z1581 32),(R Z7220 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2461 48),Z3560⟩,⟨⟨Z968,Z5810,Z968,Z968⟩,⟨(R Z1870 u116 116),Z7594,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2822,Z3823⟩⟩,⟨⟨⟨Z187,Z4501,Z187,Z187⟩,⟨(R u96 Z1247 96),(R (R Z6451 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2165,Z3193⟩,⟨⟨Z385,Z5217,Z385,Z385⟩,⟨(R u32 Z1431 32),Z6880,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u101 (R u77 Z2336 77) 101),Z3417⟩,⟨⟨(R u77 Z660 77),Z5529,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1640 32),(R Z7276 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2487 112),Z3633⟩,⟨⟨Z1010,Z5934,Z1010,Z1010⟩,⟨(R u101 Z1955 101),(R (R Z7640 u21 21) u85 85),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z2958,Z3861⟩⟩,⟨⟨⟨Z267,Z4681,Z267,Z267⟩,⟨Z1316,(R (R Z6484 u21 21) u85 85),Z1316,Z1316⟩,(R u35 Z2204 35),Z3257⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5353,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u77 Z1498 77),(R (R Z6977 u21 21) u85 85),(R u77 Z1498 77),(R u77 Z1498 77)⟩,(R u112 Z2377 112),Z3456⟩,⟨⟨(R Z748 u13 13),Z5581,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1657 96),(R (R Z7342 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u49 Z2686 49),Z3699⟩,⟨⟨Z1121,(R (R Z6053 u21 21) u85 85),Z1121,Z1121⟩,⟨(R u101 Z2018 101),(R (R Z7680 u21 21) u85 85),(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z2999,Z3989⟩⟩,⟨⟨⟨Z309,Z4820,Z309,Z309⟩,⟨(R Z1358 u74 74),Z6726,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u48 Z2243 48),Z3319⟩,⟨⟨Z545,Z5413,Z545,Z545⟩,⟨(R u96 Z1547 96),(R (R Z7114 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2410 48),Z3503⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5695,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z7512,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,Z2774,Z3762⟩,⟨⟨Z1168,(R (R (R Z6187 u21 21) u74 74) u85 85),Z1168,Z1168⟩,(R u112 Z2064 112),Z3081,Z4113⟩⟩⟩,⟨⟨⟨⟨Z161,Z4353,Z161,Z161⟩,⟨(R u32 Z1218 32),(R (R Z6356 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R Z2135 u97 97) u121 121),(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R Z352 u69 69),Z5043,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1403,(R (R Z6827 u21 21) u85 85),Z1403,Z1403⟩,Z2292,Z3366⟩,⟨⟨Z600,Z5469,Z600,Z600⟩,⟨(R u96 Z1601 96),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2473 112),Z3572⟩,⟨⟨(R u115 Z980 115),Z5824,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z7615,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,(R Z2837 u117 117),Z3830⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4577,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z6455 u21 21) u85 85),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,Z2176,Z3204⟩,⟨⟨Z404,Z5284,Z404,Z404⟩,⟨(R u96 Z1445 96),(R Z6907 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u101 (R u77 Z2341 77) 101),Z3427⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5547,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1645 96),(R (R Z7320 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u115 (R u113 Z2614 113) 115),Z3642⟩,⟨⟨Z1021,Z5980,Z1021,Z1021⟩,⟨(R u101 Z1959 101),(R (R Z7647 u21 21) u85 85),(R u101 Z1959 101),(R u101 Z1959 101)⟩,(R (R Z2967 u50 50) u57 57),Z3869⟩⟩,⟨⟨⟨Z288,Z4717,Z288,Z288⟩,⟨Z1333,(R (R Z6489 u21 21) u85 85),Z1333,Z1333⟩,Z2218,Z3261⟩,⟨⟨Z512,Z5362,Z512,Z512⟩,⟨Z1505,(R (R Z6981 u21 21) u85 85),Z1505,Z1505⟩,(R u112 Z2388 112),Z3463⟩,⟨⟨(R u77 Z764 77),Z5618,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7358,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2738,Z3706⟩,⟨⟨Z1139,Z6084,Z1139,Z1139⟩,⟨(R u48 Z2032 48),(R (R Z7684 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3018,Z4037⟩⟩,⟨⟨⟨Z316,Z4875,Z316,Z316⟩,⟨Z1371,Z6737,Z1371,Z1371⟩,(R u48 Z2253 48),Z3325⟩,⟨⟨Z555,Z5418,Z555,Z555⟩,⟨(R u96 Z1557 96),Z7123,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2430 112),Z3510⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5706,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u35 Z1822 35),Z7550,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R (R Z2783 u114 114) u117 117),Z3767⟩,⟨⟨Z1180,(R Z6224 u74 74),Z1180,Z1180⟩,(R u112 Z2071 112),Z3101,Z4181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z4241,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R Z1195 u85 85),(R (R Z6248 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2084,Z3108⟩,⟨⟨(R Z326 u3 3),Z4911,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1381,Z6808,Z1381,Z1381⟩,(R u48 Z2261 48),Z3333⟩,⟨⟨Z560,Z5435,Z560,Z560⟩,⟨Z1572,(R Z7181 u74 74),Z1572,Z1572⟩,(R u112 Z2435 112),Z3534⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5775,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1857,(R (R Z7574 u21 21) u85 85),Z1857,Z1857⟩,Z2797,Z3793⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4409,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u96 Z1235 96),Z6424,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2146,Z3163⟩,⟨⟨Z359,Z5089,Z359,Z359⟩,⟨Z1411,Z6835,Z1411,Z1411⟩,(R u101 Z2326 101),Z3385⟩,⟨⟨(R Z617 u74 74),Z5498,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1606 96),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2478 112),Z3615⟩,⟨⟨(R u52 Z993 52),Z5849,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R Z1946 u37 37),Z7630,(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z2870,Z3849⟩⟩,⟨⟨⟨Z247,Z4633,Z247,Z247⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z6473 u21 21) u85 85),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R Z2186 u74 74),Z3222⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5332,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u96 Z1456 96),(R (R Z6959 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2359 48),Z3436⟩,⟨⟨(R Z695 u13 13),Z5562,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1650 96),(R (R Z7332 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u52 Z2647 52),Z3651⟩,⟨⟨(R Z1040 u116 116),Z6003,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1976,(R (R Z7668 u21 21) u85 85),Z1976,Z1976⟩,Z2988,Z3880⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4800,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1342,Z6532,Z1342,Z1342⟩,(R Z2236 u99 99),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5389,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2403 48),Z3489⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5668,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7502 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2749,Z3735⟩,⟨⟨(R Z1145 u85 85),(R (R Z6122 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2044 48),Z7713,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3031,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4281,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1203 32),Z6280,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3119⟩,⟨⟨Z336,Z4942,Z336,Z336⟩,⟨Z1396,Z6817,Z1396,Z1396⟩,(R u112 Z2275 112),Z3341⟩,⟨⟨Z564,Z5439,Z564,Z564⟩,⟨(R u32 Z1576 32),(R Z7213 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2457 48),Z3553⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5786,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1867 u99 99) u116 116),Z7578,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R Z2813 u51 51),Z3810⟩⟩,⟨⟨⟨Z184,Z4485,Z184,Z184⟩,⟨(R u96 Z1242 96),Z6448,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2158,Z3189⟩,⟨⟨Z378,Z5164,Z378,Z378⟩,⟨(R u32 Z1425 32),Z6846,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2333,Z3399⟩,⟨⟨(R u77 Z650 77),Z5508,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1630 32),(R Z7255 u74 74),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u112 Z2483 112),Z3619⟩,⟨⟨(R u52 Z1005 52),Z5865,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1951 101),(R (R Z7636 u21 21) u85 85),(R u101 Z1951 101),(R u101 Z1951 101)⟩,(R Z2891 u116 116),Z3856⟩⟩,⟨⟨⟨Z261,Z4657,Z261,Z261⟩,⟨Z1307,(R (R Z6478 u21 21) u85 85),Z1307,Z1307⟩,Z2192,Z3249⟩,⟨⟨Z472,Z5337,Z472,Z472⟩,⟨Z1479,(R (R Z6971 u21 21) u85 85),Z1479,Z1479⟩,(R u48 Z2364 48),Z3452⟩,⟨⟨Z741,Z5573,Z741,Z741⟩,⟨(R u96 Z1654 96),(R (R Z7339 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u52 (R (R Z2651 u50 50) u51 51) 52),Z3679⟩,⟨⟨Z1115,Z6020,Z1115,Z1115⟩,⟨(R u101 Z2006 101),(R (R Z7672 u21 21) u85 85),(R u101 Z2006 101),(R u101 Z2006 101)⟩,(R (R Z2996 u114 114) u121 121),Z3886⟩⟩,⟨⟨⟨Z303,Z4808,Z303,Z303⟩,⟨Z1355,Z6696,Z1355,Z1355⟩,(R Z2240 u99 99),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z541,Z5408,Z541,Z541⟩,⟨(R u32 Z1534 32),(R (R Z7108 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2407 48),Z3496⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5681,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u35 Z1770 35),(R (R Z7509 u21 21) u85 85),(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R Z2756 u50 50),Z3758⟩,⟨⟨Z1155,(R Z6184 u74 74),Z1155,Z1155⟩,⟨(R u48 Z2050 48),Z7768,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3052,Z4097⟩⟩⟩,⟨⟨⟨⟨Z141,Z4301,Z141,Z141⟩,⟨(R u32 Z1212 32),Z6292,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R Z2131 u97 97),Z3134⟩,⟨⟨(R Z348 u69 69),Z5001,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1400,(R (R Z6824 u21 21) u85 85),Z1400,Z1400⟩,(R u112 Z2285 112),Z3355⟩,⟨⟨Z588,Z5454,Z588,Z588⟩,⟨(R u32 Z1582 32),(R Z7224 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2469 48),Z3561⟩,⟨⟨(R u115 Z969 115),Z5813,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u101 Z1899 101),Z7595,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2823,Z3824⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4509,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1254,(R (R Z6452 u21 21) u85 85),Z1254,Z1254⟩,Z2167,Z3194⟩,⟨⟨Z400,Z5229,Z400,Z400⟩,⟨(R u32 Z1432 32),Z6883,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u101 Z2338 101),Z3418⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5534,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u32 Z1642 32),(R Z7290 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2501 49),Z3637⟩,⟨⟨Z1016,Z5954,Z1016,Z1016⟩,⟨(R u101 Z1956 101),(R (R Z7641 u21 21) u85 85),(R u101 Z1956 101),(R u101 Z1956 101)⟩,Z2959,Z3863⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4689,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1317,(R (R Z6485 u21 21) u85 85),Z1317,Z1317⟩,Z2205,Z3258⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5357,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1499,(R (R Z6978 u21 21) u85 85),Z1499,Z1499⟩,(R u112 Z2385 112),Z3458⟩,⟨⟨Z749,Z5583,Z749,Z749⟩,⟨(R u96 Z1658 96),Z7343,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u49 Z2692 49),Z3701⟩,⟨⟨Z1133,(R (R Z6054 u21 21) u85 85),Z1133,Z1133⟩,⟨(R u101 Z2019 101),(R (R Z7681 u21 21) u85 85),(R u101 Z2019 101),(R u101 Z2019 101)⟩,Z3005,Z4009⟩⟩,⟨⟨⟨Z310,Z4843,Z310,Z310⟩,⟨(R Z1359 u74 74),Z6727,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2247 48),Z3320⟩,⟨⟨Z548,Z5414,Z548,Z548⟩,⟨(R u96 Z1548 96),(R (R Z7115 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2411 48),Z3505⟩,⟨⟨Z883,Z5696,Z883,Z883⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z7515,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,Z2780,Z3763⟩,⟨⟨(R Z1169 u21 21),(R (R (R Z6188 u21 21) u74 74) u85 85),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u112 Z2065 112),Z3082,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4361,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),(R (R Z6401 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2136,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z353,Z5044,Z353,Z353⟩,⟨Z1405,(R (R Z6828 u21 21) u85 85),Z1405,Z1405⟩,Z2295,Z3373⟩,⟨⟨(R Z612 u74 74),Z5470,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1602 96),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2474 112),Z3575⟩,⟨⟨(R u115 Z982 115),Z5825,(R u115 Z982 115),(R u115 Z982 115)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z7616,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,Z2840,Z3842⟩⟩,⟨⟨⟨Z192,Z4585,Z192,Z192⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z6456 u21 21) u85 85),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,Z2179,Z3205⟩,⟨⟨Z405,Z5299,Z405,Z405⟩,⟨(R u96 Z1446 96),(R Z6910 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2348,Z3428⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5548,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1646 96),Z7325,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u115 (R u113 Z2616 113) 115),Z3644⟩,⟨⟨Z1023,(R (R Z5981 u21 21) u85 85),Z1023,Z1023⟩,⟨(R u101 Z1960 101),(R (R Z7648 u21 21) u85 85),(R u101 Z1960 101),(R u101 Z1960 101)⟩,(R (R Z2968 u50 50) u57 57),Z3873⟩⟩,⟨⟨⟨Z289,Z4721,Z289,Z289⟩,⟨Z1335,(R (R Z6490 u21 21) u85 85),Z1335,Z1335⟩,Z2219,Z3262⟩,⟨⟨Z518,Z5376,Z518,Z518⟩,⟨(R u77 Z1508 77),(R Z7040 u74 74),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u112 Z2389 112),Z3464⟩,⟨⟨Z775,Z5624,Z775,Z775⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7489 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2742,Z3708⟩,⟨⟨Z1140,Z6092,Z1140,Z1140⟩,⟨(R u48 Z2035 48),(R (R Z7685 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3020 u51 51) u57 57),Z4041⟩⟩,⟨⟨⟨Z320,Z4891,Z320,Z320⟩,⟨Z1374,(R (R (R Z6752 u21 21) u74 74) u85 85),Z1374,Z1374⟩,(R u48 Z2254 48),Z3326⟩,⟨⟨Z556,Z5431,Z556,Z556⟩,⟨(R u96 Z1558 96),Z7153,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2431 112),Z3527⟩,⟨⟨Z920,Z5707,Z920,Z920⟩,⟨(R u52 (R u35 Z1826 35) 52),(R (R Z7567 u21 21) u85 85),(R u52 (R u35 Z1826 35) 52),(R u52 (R u35 Z1826 35) 52)⟩,(R (R Z2785 u114 114) u117 117),Z3769⟩,⟨⟨Z1181,Z6244,Z1181,Z1181⟩,(R u112 Z2073 112),(R Z3103 u116 116),Z4205⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25638 ok25638)
