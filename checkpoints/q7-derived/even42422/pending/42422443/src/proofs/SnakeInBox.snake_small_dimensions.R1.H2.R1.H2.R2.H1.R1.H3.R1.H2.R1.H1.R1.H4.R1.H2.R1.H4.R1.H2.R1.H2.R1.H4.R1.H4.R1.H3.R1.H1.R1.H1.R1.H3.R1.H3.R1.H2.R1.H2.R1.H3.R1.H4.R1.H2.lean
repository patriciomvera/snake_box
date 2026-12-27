import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s16252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 990879885126139936) (lf 57349) (lf 57349)) (lf 33539064504365) (lf 16175169744) (lf 9298167903037351002136)) (node (node (lf 10182981059645284696068) (lf 8707863116264642429008) (lf 10182981059645284696068) (lf 10182981059645284696068)) (lf 15906611405) (lf 140754603131102) (lf 9150666030031676768320)) (node (lf 1826977) (lf 123709890928797) (lf 3424565) (lf 1112503469786923068)) (node (lf 59927477723173) (lf 16510673122) (lf 105563585773596) (lf 7674539165976971395084))) (node (node (node (lf 1089541) (lf 8707863089876363362336) (lf 1089541) (lf 1089541)) (lf 139100905906333) (lf 16980582645) (lf 7084360464600666636328)) (node (lf 101165808427158) (lf 14430150867) (lf 70926084087873) (lf 9150621013826612281444)) (node (lf 123708011454617) (lf 14967070935) (lf 3293521) (lf 7674476113383164837896)) (node (lf 62126769446953) (lf 15906726115) (lf 123157382692916) (lf 7674692288364302270476))) (node (node (node (lf 22541666164743) (lf 8707800041680603316260) (lf 22541666164743) (lf 22541666164743)) (lf 15369674953) (lf 136905708437688) (lf 8855392010868080934952)) (node (lf 4093878299) (lf 6510272597) (lf 3260681) (lf 846775145632071692)) (node (lf 125905424130181) (lf 53332555735073) (lf 3260781) (lf 8117288043145546956808)) (node (lf 846777897163571364) (lf 9298240007368016167116) (lf 139653010145376) (lf 6936696432321592819738))) (node (node (node (lf 1206988891270258698) (lf 1062971565098647600) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 14027399305) (lf 141304224719069) (lf 8855301941074556616748)) (node (lf 103914654638235) (lf 14967070931) (lf 3195163) (lf 846775147242684452)) (node (lf 12349415560) (lf 9445746397716005126304) (lf 1080987063388209163) (lf 8117414143935113560072)) (node (lf 12953526441) (lf 925745) (lf 8264916047727113371672) (lf 8707709964190497603610)))) (node (node (node (node (lf 90119) (lf 7674692299359418548256) (lf 90119) (lf 90119)) (lf 35738221977645) (lf 2056437) (lf 9298239960631389061144)) (node (node (lf 14429659287) (lf 9445732885811436437596) (lf 14429659287) (lf 14429659287)) (lf 663631) (lf 70927023841393) (lf 1080989268317175908)) (node (lf 35736342732825) (lf 8265136760400524181660) (lf 3440955) (lf 1153024870713393212)) (node (lf 11611185293) (lf 8121098343) (lf 98967321215016) (lf 8117288045344570212364))) (node (node (node (lf 106501) (lf 936838887815643172) (lf 106501) (lf 106501)) (lf 4362592315) (lf 16980549861) (lf 8855247895680004816936)) (node (lf 10404368996933625331722) (lf 14430134419) (lf 141303956119745) (lf 806221308240166920)) (node (lf 1859747) (lf 70925010329693) (lf 3195229) (lf 9445363544462503018504)) (node (lf 1369155863667154988) (lf 2056427) (lf 105565599039546) (lf 9445579719443640451084))) (node (node (node (lf 1188972293469052932) (lf 936852081955274800) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 116561924391044) (lf 16980598971) (lf 9150611973642008690728)) (node (lf 51131384569883) (lf 8120868889) (lf 3195149) (lf 806232304564568090)) (node (lf 8412526037914533249156) (lf 8657838113) (lf 3252619) (lf 6936714436824497684488)) (node (lf 1098981675319574692) (lf 9298226494919463764140) (lf 6198808653873847435288) (lf 8707583863400931000346))) (node (node (node (lf 112161730035853) (lf 8191291220809935880252) (lf 112161730035853) (lf 112161730035853)) (lf 12175328519692063621130) (lf 139104664527069) (lf 7084387492795500675124)) (node (lf 121508719730843) (lf 16846119067) (lf 3211553) (lf 103366105989168)) (node (lf 12550774947) (lf 15772459235) (lf 94568200896536) (lf 8117504215927661133832)) (node (lf 16711622825) (lf 8657969261) (lf 8264952076524132401176) (lf 8707854079378573721626)))) (node (node (node (node (lf 155659) (lf 9445579730438756728864) (lf 155659) (lf 155659)) (lf 68723570810909) (lf 2023603) (lf 8855193845887406506012)) (node (lf 1253401) (lf 184724396580942) (lf 70927023808577) (lf 1117024662405972080)) (node (lf 10625756967207516209176) (lf 9298167940976408625308) (lf 3547567) (lf 1062963873282097232)) (node (lf 15906218125) (lf 7584129065) (lf 98967589650476) (lf 8117306059743079727116))) (node (node (node (lf 11074084997) (lf 1153011673150652452) (lf 11074084997) (lf 11074084997)) (lf 70922862567457) (lf 16443547829) (lf 8412553059507934543912)) (node (lf 14698373275) (lf 761941) (lf 9482770506746634698944) (lf 98415417884680)) (node (lf 88253503491431971867082756) (lf 6510338081) (lf 3342685) (lf 7674539163777948139528)) (node (lf 1482931) (lf 13429734148749317144620) (lf 131954281152576) (lf 9445669791436188024844))) (node (node (node (lf 109961364447364) (lf 1153024867290284080) (lf 109961364447364) (lf 109961364447364)) (lf 15503909065) (lf 16846119099) (lf 9298194933431208296488)) (node (lf 33537319477261) (lf 6376104027) (lf 3326221) (lf 846775146974248992)) (node (lf 26940786647049) (lf 123710025212065) (lf 3539325) (lf 8707601867903835865096)) (node (lf 2023609) (lf 1648386740367212622) (lf 8855139800492854706200) (lf 846761396367917082))) (node (node (node (lf 10403111059) (lf 8707854098070271393852) (lf 10403111059) (lf 10403111059)) (lf 15705260236) (lf 9445872513900345131196) (lf 8855392017465150701620)) (node (lf 121508719730829) (lf 12839366271999406669852) (lf 3326241) (lf 114357195898928)) (node (lf 1417261) (lf 7315693605) (lf 13423018008) (lf 8191345235418162102280)) (node (lf 94905178124558541550665754) (lf 70926084186161) (lf 8264979098121896673304) (lf 6936714450018637217824)))) (node (node (node (node (lf 1204357) (lf 9445669802431304302624) (lf 1204357) (lf 1204357)) (lf 139101174472877) (lf 1859763) (lf 6641602578033813061672)) (node (lf 2214797321) (lf 184725470445649) (lf 70926889525313) (lf 9298240000213807661152)) (node (lf 15100813465) (lf 12913153249393756520526) (lf 3178833) (lf 5903588682303826657288)) (node (lf 130304812884109) (lf 1621357445350457384) (lf 139649520484396) (lf 990868890009862156))) (node (node (node (lf 1351813) (lf 8707709969688055742500) (lf 1351813) (lf 1351813)) (lf 106115490054304) (lf 2023655) (lf 1026930677478359080)) (node (lf 18143888236557) (lf 1761367) (lf 3547567) (lf 1062947927477813256)) (node (lf 95119098552483) (lf 6510321745) (lf 3309929) (lf 6051252706886319079432)) (node (lf 1482805) (lf 139104127639781) (lf 131955757547606) (lf 9445732841830971326476))) (node (node (node (lf 221195) (lf 1153035862406725680) (lf 221195) (lf 221195)) (lf 15436792008) (lf 114852675792889672658288700) (lf 7084360466799689891884)) (node (lf 6241361933) (lf 14967087323) (lf 3277077) (lf 990890335050367008)) (node (lf 101716168319113) (lf 141302345474209) (lf 1080947480969371672) (lf 999873890375565320)) (node (lf 12953526453) (lf 7584194641) (lf 8264898033328603856920) (lf 1062934181702926362))) (node (node (node (lf 5704687641) (lf 9445795918614033694780) (lf 5704687641) (lf 5704687641)) (lf 14027432077) (lf 9445872510601273245884) (lf 9298023806540972556346)) (node (lf 990895282853224588) (lf 123709890978005) (lf 3309861) (lf 135804584968240)) (node (lf 33538393350157) (lf 15906676901) (lf 136349643374616) (lf 9445795890026731372552)) (node (lf 1548349) (lf 7583965233) (lf 8855392002071987912728) (lf 8707601881097975398432))))) (node (node (node (node (node (lf 155653) (lf 999887084515098656) (lf 155653) (lf 155653)) (lf 33539064504349) (lf 140753663525072) (lf 8855464059666025971736)) (node (node (lf 10182981059645553131524) (lf 9445732879214366670928) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 14832738445) (lf 140204511772894) (lf 9372026958916594040896)) (node (lf 1826971) (lf 139103322218653) (lf 3522869) (lf 999902483382517820)) (node (lf 59926403915789) (lf 7584145509) (lf 116558702215196) (lf 8117261023746805940236))) (node (node (node (lf 872488965) (lf 9445732852826087604256) (lf 872488965) (lf 872488965)) (lf 9298023808194401697964) (lf 16712114405) (lf 7822230227550390878248)) (node (lf 101165808427144) (lf 14698586323) (lf 141304358772929) (lf 9150666049822886068324)) (node (lf 1008911880453062808) (lf 1843297) (lf 3342673) (lf 8117197971152999383048)) (node (lf 1369129474381414440) (lf 16846266603) (lf 125356405981236) (lf 8117414146134136815628))) (node (node (node (lf 9740061028098481635332) (lf 8707854084876131860516) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 15369576581) (lf 140754200477880) (lf 8855446054063609479208)) (node (lf 6241361947) (lf 8120885333) (lf 3293449) (lf 936847138179645452)) (node (lf 6641602578041397330052) (lf 70925010313249) (lf 3309933) (lf 8191075019440519381000)) (node (lf 9002857885867424759972) (lf 9298240007368016167084) (lf 131956697071716) (lf 7674566195271317061658))) (node (node (node (lf 9887652997285959254020) (lf 1153043558988234800) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 745551) (lf 141304224653533) (lf 9298023798844391161900)) (node (lf 121506840682651) (lf 16846151899) (lf 3277083) (lf 936847139790258212)) (node (lf 1417379) (lf 1153045214564843680) (lf 1080987063388209219) (lf 8191201120230085984264)) (node (lf 12953526425) (lf 8657969233) (lf 8855211858086892765208) (lf 8117504225823265783834)))) (node (node (node (node (lf 155655) (lf 8117414157129253093408) (lf 155655) (lf 155655)) (lf 68723839311925) (lf 2007267) (lf 9372026936926361485336)) (node (node (lf 1237139) (lf 9445795937305731367006) (lf 1237139) (lf 1237139)) (lf 778319) (lf 70927023841345) (lf 1117018065336205412)) (node (lf 1297071879269613592) (lf 9298167940976811344028) (lf 3350935) (lf 1153057306910392380)) (node (lf 15906218149) (lf 7584145449) (lf 13423149096) (lf 8191075021639542636556))) (node (node (node (lf 2483134469) (lf 990882084149395492) (lf 2483134469) (lf 2483134469)) (lf 1581121) (lf 16980549845) (lf 9150395800859894513704)) (node (lf 85232590957988797898440714) (lf 14698569875) (lf 141303419248833) (lf 806229004821676040)) (node (lf 1351717) (lf 53332690051105) (lf 3244381) (lf 5903651732698609958920)) (node (lf 11216124835161333661736) (lf 1941613) (lf 123157785346106) (lf 8117504218126684389388))) (node (node (node (lf 92919001325701) (lf 990895278289027120) (lf 92919001325701) (lf 92919001325701)) (lf 125358017413252) (lf 17114816747) (lf 9298185926231953539112)) (node (lf 2214830093) (lf 1549304248956272664) (lf 3244301) (lf 98416625844250)) (node (lf 8412526040113556504708) (lf 70925010214945) (lf 3449251) (lf 7674584199774221926408)) (node (lf 93696104730989123072213014) (lf 9298240007367613317292) (lf 6641530511643681980440) (lf 738675004505620506))) (node (node (node (lf 918828892453707908) (lf 8707800054874742849596) (lf 918828892453707908) (lf 918828892453707908)) (lf 1794253) (lf 139104664395965) (lf 9297996781644673400884)) (node (lf 103914654638221) (lf 9224371956933029675162) (lf 3244321) (lf 135802302988336)) (node (lf 1925283) (lf 15772475619) (lf 98966247473176) (lf 8191291192222633558024)) (node (lf 16711622809) (lf 7584194641) (lf 8855247886883911794712) (lf 8707863086577828479002)))) (node (node (node (node (lf 286739) (lf 8117504229121800667168) (lf 286739) (lf 286739)) (lf 139100906021045) (lf 2056419) (lf 8855211860285916020764)) (node (lf 2214797321) (lf 184725470322766) (lf 70927023743073) (lf 8855446078252865290324)) (node (lf 10805813401) (lf 1826911) (lf 3162443) (lf 1153035865829670992)) (node (lf 103915460010125) (lf 8120999977) (lf 105564659515436) (lf 8191093036038052151308))) (node (node (node (lf 1122437) (lf 7674692301558441803812) (lf 1122437) (lf 1122437)) (lf 70922862469153) (lf 16443416757) (lf 9297996775047603634216)) (node (lf 981886983818403986) (lf 14832804051) (lf 9482770504547611443392) (lf 135798813229064)) (node (lf 88255274414894044227608610) (lf 70925010329681) (lf 3162463) (lf 8117261021547782684680)) (node (lf 1532083) (lf 13429788193594314407980) (lf 138551351017536) (lf 8191345237617185357836))) (node (node (node (lf 109962438189188) (lf 990906273405468720) (lf 109962438189188) (lf 109962438189188)) (lf 15436792008) (lf 2072701) (lf 9150666016837537234984)) (node (lf 51129505521677) (lf 8255152219) (lf 3178773) (lf 1112492472791433248)) (node (lf 3288670245) (lf 123710025113761) (lf 3383707) (lf 846751500763267080)) (node (lf 1466519) (lf 1974385) (lf 9371648634557661675544) (lf 936833390257504282))) (node (node (node (lf 14161240211) (lf 9445723861019995635772) (lf 14161240211) (lf 14161240211)) (lf 1712333) (lf 9445872513900345000124) (lf 9150666023434607001652)) (node (lf 846764701413228684) (lf 12839492374438441861148) (lf 3195173) (lf 135803645329456)) (node (lf 33538393350181) (lf 15906676963) (lf 116558433779736) (lf 8707854069482969071624)) (node (lf 12685107355) (lf 62129722499121) (lf 8265006119719660945432) (lf 7674584212968361459744)))) (node (node (node (node (lf 1335429) (lf 8191345248612301635616) (lf 1335429) (lf 1335429)) (lf 139101174472861) (lf 1728691) (lf 8264916056523206393896)) (node (lf 101715631349897) (lf 123159329734856) (lf 70926621089889) (lf 9372026976508780085344)) (node (lf 15101075617) (lf 12913288357932669026382) (lf 3211601) (lf 6051162634893771505672)) (node (lf 1062952877763625100) (lf 1621361844068057128) (lf 102266661453876) (lf 999876089398820876))) (node (node (node (lf 1543577607) (lf 9445579732637779984420) (lf 1543577607) (lf 1543577607)) (lf 140750441906360) (lf 2023639) (lf 1035937876733116456)) (node (lf 33537319477275) (lf 14967038163) (lf 3383707) (lf 806232303625043980)) (node (lf 125905424130211) (lf 8657838173) (lf 3178861) (lf 720650710391455752)) (node (lf 4094074917) (lf 130307900350637) (lf 125359358771296) (lf 9445795892225754628108))) (node (node (node (lf 1155085) (lf 999920069864292400) (lf 1155085) (lf 1155085)) (lf 1884374) (lf 139105067180221) (lf 9297969755648862617644)) (node (lf 6241624093) (lf 14832853203) (lf 3293461) (lf 1062947929088426016)) (node (lf 101166412497032) (lf 141302345375905) (lf 1080949679992627228) (lf 1062924286098276360)) (node (lf 12416622761) (lf 7584194609) (lf 8412471985918548705304) (lf 1153006175592513562))) (node (node (node (lf 10182836931263069306884) (lf 8191345275000580702288) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 1810637) (lf 8658083935) (lf 8855446067257749012544)) (node (lf 1319067) (lf 139103322218715) (lf 3211569) (lf 129754385449008)) (node (lf 59927477755949) (lf 16443547813) (lf 138548666662936) (lf 5903651734897633214476)) (node (lf 35738222026805) (lf 70926083956785) (lf 8855401009271242670104) (lf 9445471644047699640352))))) (node (node (node (node (node (lf 286725) (lf 1062937480237809696) (lf 286725) (lf 286725)) (lf 68723570860085) (lf 17181843664) (lf 8855473066865280729112)) (node (node (lf 10182981059645553180676) (lf 9445795929609149972560) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 15906480269) (lf 2105473) (lf 9372062987713613070400)) (node (lf 122056529363094) (lf 139103053717661) (lf 3359031) (lf 1062952878165819452)) (node (lf 59927477723149) (lf 8121016421) (lf 123155772080156) (lf 720652909414711308))) (node (node (node (lf 73733) (lf 9445795903220870905888) (lf 73733) (lf 73733)) (lf 9298023808194401697948) (lf 16712114389) (lf 8264952085320225423400)) (node (lf 1269787) (lf 14295916691) (lf 141304224751809) (lf 9150666050922397696102)) (node (lf 1351843) (lf 6510338141) (lf 3227993) (lf 8190984947447971807240)) (node (lf 11216124835161333661736) (lf 1941739) (lf 136351522422836) (lf 8191201122429109239820))) (node (node (node (lf 1188963496369373188) (lf 8707863092075386617892) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 15369674885) (lf 8389615675) (lf 8486529186987256873000)) (node (lf 33537051025421) (lf 8120885273) (lf 3326217) (lf 1112503466565697548)) (node (lf 8412526040113757855906) (lf 8657838161) (lf 3285391) (lf 8707583853505326350344)) (node (lf 1098981675520925874) (lf 8855504637150434525356) (lf 131956831289446) (lf 8117288053041151606810))) (node (node (node (lf 112160656171140) (lf 1153051255569743920) (lf 112160656171140) (lf 112160656171140)) (lf 876623) (lf 141304224653501) (lf 1080973873275338796)) (node (lf 103914386186381) (lf 14967070875) (lf 3293467) (lf 1112503468176310308)) (node (lf 1532077) (lf 1153045214430625952) (lf 85772107743256) (lf 8707709954294892953608)) (node (lf 16711688377) (lf 8657969201) (lf 7084360455804573614104) (lf 8191291202118238208026)))) (node (node (node (node (lf 286727) (lf 8191201133424225517600) (lf 286727) (lf 286727)) (lf 68723839311917) (lf 2007251) (lf 6641584557038233780252)) (node (lf 14429642899) (lf 1712209) (lf 70927023808625) (lf 1080990367828803686)) (node (lf 1297089471455658008) (lf 9298167940976811278492) (lf 3375425) (lf 990906279244038224)) (node (lf 12684992653) (lf 8121016361) (lf 123156577386536) (lf 738667307924226060))) (node (node (node (lf 303109) (lf 999889283538354212) (lf 303109) (lf 303109)) (lf 35738221944865) (lf 16980549813) (lf 9297969753449839362088)) (node (lf 120409073885339) (lf 981902380739747986) (lf 9482770506747171700960) (lf 1112473779482869768)) (node (lf 55528894308389) (lf 6510338129) (lf 3277149) (lf 693629112627183624)) (node (lf 434227) (lf 68726792429613) (lf 138550948364346) (lf 8191291194421656813580))) (node (node (node (lf 110512261243017) (lf 999902477677985840) (lf 110512261243017) (lf 110512261243017)) (lf 125358554284164) (lf 17114816731) (lf 8855473075661373751336)) (node (lf 4093911069) (lf 1549304248956256280) (lf 3260685) (lf 1112479278651703328)) (node (lf 8412526040113757855876) (lf 123710025212113) (lf 3187075) (lf 8117306057544056471560)) (node (lf 1515699) (lf 13503584177088205996110) (lf 7084252369413516525592) (lf 7674584209669826576410))) (node (node (node (lf 1204243) (lf 9445669817824467091516) (lf 1204243) (lf 1204243)) (lf 1925325) (lf 139104127525053) (lf 8855301945472603127860)) (node (lf 121506840682637) (lf 1810525) (lf 3277089) (lf 114354578415664)) (node (lf 1925307) (lf 15504007331) (lf 102264782405656) (lf 8707800026287440527368)) (node (lf 11584834534455804051482) (lf 7584194609) (lf 9150395792063801491480) (lf 9445795899922336022554)))) (node (node (node (node (lf 548883) (lf 8191291205416773091360) (lf 548883) (lf 548883)) (lf 103916399599773) (lf 2056371) (lf 1080973872201596956)) (node (lf 270361) (lf 1513271053890756686) (lf 70927023743041) (lf 8855446079352376918102)) (node (lf 12953329821) (lf 69825364451415) (lf 3195211) (lf 1112518865231642718)) (node (lf 130304812884133) (lf 8121098281) (lf 123156845821996) (lf 846753699786522636))) (node (node (node (lf 11074117765) (lf 8117414159328276348964) (lf 11074117765) (lf 11074117765)) (lf 96718788228421268288241712) (lf 2040055) (lf 8412580081105698816040)) (node (lf 1286173) (lf 16443482325) (lf 9482761497348356702400) (lf 936847137911209992)) (node (lf 88255274378863047984037892) (lf 53332689952801) (lf 3211615) (lf 8191047997842755108872)) (node (lf 1466531) (lf 13429788191944845590572) (lf 15034024032) (lf 8707854071681992327180))) (node (node (node (lf 900812294652502148) (lf 999913472794427440) (lf 900812294652502148) (lf 900812294652502148)) (lf 1753288) (lf 68726792364093) (lf 9298275998224501112872)) (node (lf 51131384602653) (lf 6241869851) (lf 3195157) (lf 936847139521822752)) (node (lf 2751766537) (lf 141302345474257) (lf 12885450816) (lf 936823494652854280)) (node (lf 135252279705750) (lf 925805) (lf 6641584554839210524696) (lf 990876586591256602))) (node (node (node (lf 945853788618670227) (lf 8707863105269526151228) (lf 945853788618670227) (lf 945853788618670227)) (lf 14832771277) (lf 9445872513899808129212) (lf 9298239976024551850036)) (node (lf 990879889489084556) (lf 12839492372788973043740) (lf 3227941) (lf 120958292295728)) (node (lf 26941055082509) (lf 15369789605) (lf 123155503644696) (lf 9445723832432693313544)) (node (lf 16845873339) (lf 8657969233) (lf 8855301930079440338968) (lf 8117306070738196004896)))) (node (node (node (node (lf 1335443) (lf 8707854082677108604960) (lf 1335443) (lf 1335443)) (lf 103915996946589) (lf 9224480056518695862450) (lf 8855211866882985787432)) (node (lf 828750302635278472) (lf 131955422757064) (lf 70926621089857) (lf 9372063005305799114848)) (node (lf 106113677893785) (lf 15101321431) (lf 3244369) (lf 630578717843881992)) (node (lf 62125695672361) (lf 1925227) (lf 105565196386356) (lf 1062926485121531916))) (node (node (node (lf 2617319431) (lf 8117504231320823922724) (lf 2617319431) (lf 2617319431)) (lf 140750441906336) (lf 1056889) (lf 1080973873006903336)) (node (lf 51129505521691) (lf 14967038103) (lf 3211529) (lf 806234502648332300)) (node (lf 95119098552453) (lf 6510321697) (lf 3195245) (lf 6936696422425988169736)) (node (lf 93091568025198314593337380) (lf 132507057823917) (lf 131956428636256) (lf 6051252716781923729434))) (node (node (node (lf 1206980094170578948) (lf 1062970465587003440) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1712329) (lf 139105067049149) (lf 7084387488397454164012)) (node (lf 51131384569869) (lf 16846135515) (lf 3326229) (lf 1112518861070893088)) (node (lf 12349415588) (lf 1153045214564942032) (lf 1080956277062172683) (lf 1152996279987863560)) (node (lf 12416622745) (lf 1056881) (lf 8855193843688383250456) (lf 7674692296060883664922))) (node (node (node (lf 10182981046451145162756) (lf 8707854109065387671632) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 1941709) (lf 1153061709118619870) (lf 9150593972437638709312)) (node (lf 14966595739) (lf 139103053766869) (lf 3244337) (lf 140749501890608)) (node (lf 59926672416781) (lf 1099008066820260004) (lf 139648178307096) (lf 693631311650439180)) (node (lf 35738222026797) (lf 141303419347153) (lf 8486511163792654336024) (lf 846764694902800416))))) (node (node (node (node (node (lf 548869) (lf 1153009474127396896) (lf 548869) (lf 548869)) (lf 68723570860077) (lf 140753663525072) (lf 9150666008041444212760)) (node (node (lf 1253527) (lf 8707863122861712195676) (lf 1253527) (lf 1253527)) (lf 6376005711) (lf 70927023841401) (lf 1080987069293920352)) (node (lf 1318945) (lf 9298167940976811344076) (lf 3359035) (lf 1112518862949941308)) (node (lf 12684992677) (lf 6913040425) (lf 94569274638376) (lf 7674566187574735667212))) (node (node (node (lf 2483101701) (lf 846766893926055972) (lf 2483101701) (lf 2483101701)) (lf 9298023808194401632412) (lf 16712114357) (lf 8412526037910170271784)) (node (lf 10404224881745549475850) (lf 14698602707) (lf 141303956250817) (lf 9372063014101892137072)) (node (lf 15235063971) (lf 53332690051153) (lf 3178845) (lf 8707493781512778776584)) (node (lf 1369155862660481064) (lf 1925347) (lf 138550545711156) (lf 8707709956493916209164))) (node (node (node (lf 1188972292462395396) (lf 9445795905419894161444) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 125358554317000) (lf 16980599019) (lf 8855464068462118993960)) (node (lf 51129237069837) (lf 8120967253) (lf 3178765) (lf 1062947927746248716)) (node (lf 8412490009117514285188) (lf 6510223393) (lf 3309935) (lf 738665108900970504)) (node (lf 1098979476296319140) (lf 9298240007368015970476) (lf 136355548954736) (lf 8191075029336124031002))) (node (node (node (lf 112161729912964) (lf 8117504244514963456060) (lf 112161729912964) (lf 112161729912964)) (lf 876635) (lf 141304224522429) (lf 9298239971626505338924)) (node (lf 121506572230797) (lf 14698569883) (lf 3178785) (lf 1062947929356861476)) (node (lf 1925293) (lf 15504023779) (lf 92369177608216) (lf 9445579717244617195528)) (node (lf 12416524441) (lf 7583965233) (lf 7822230218754297856024) (lf 8707800036183045177370)))) (node (node (node (node (lf 548871) (lf 8707709967489032486944) (lf 548871) (lf 548871)) (lf 68723570810925) (lf 2007219) (lf 8264898035527627112476)) (node (lf 1761431) (lf 1513271053890756686) (lf 70927023808609) (lf 1117019164847833190)) (node (lf 1297089473536073756) (lf 9298154428528259072156) (lf 3522881) (lf 1112510068198965328)) (node (lf 15906349229) (lf 8121098341) (lf 131952670539816) (lf 7674584201973245181964))) (node (node (node (lf 9463472261) (lf 1062939679261065252) (lf 9463472261) (lf 9463472261)) (lf 70922862567473) (lf 16443547861) (lf 7084387486198430908456)) (node (lf 12550627475) (lf 1744981) (lf 9482770506747171569856) (lf 806234502379896840)) (node (lf 55528894341157) (lf 8657838175) (lf 3293533) (lf 6936669400828223897608)) (node (lf 483379) (lf 13429788193594314408036) (lf 123158187999296) (lf 8707800028486463782924))) (node (node (node (lf 92369178402948) (lf 1062952873400696880) (lf 92369178402948) (lf 92369178402948)) (lf 125358554316932) (lf 17114816699) (lf 9150620980841263448104)) (node (lf 6241394717) (lf 1794139) (lf 3293453) (lf 98417028497440)) (node (lf 1384489) (lf 141302345490653) (lf 3219847) (lf 8191093033839028895752)) (node (lf 1515671) (lf 1648379043383132238) (lf 8264843990133075312664) (lf 8117306067439661121562))) (node (node (node (lf 221203) (lf 8191345264005464424508) (lf 221203) (lf 221203)) (lf 1925339) (lf 9445872513900345131228) (lf 9298023803242437673012)) (node (lf 121508719763613) (lf 12839492374438441861204) (lf 3293473) (lf 114361222430768)) (node (lf 128655344107682) (lf 1876069) (lf 105563317338136) (lf 9445669789237164769288)) (node (lf 11585104751533025091634) (lf 70926084186193) (lf 7084387477402337886232) (lf 738678303040503840)))) (node (node (node (node (lf 548899) (lf 8707800039481580060704) (lf 548899) (lf 548899)) (lf 106115557073053) (lf 1859795) (lf 9372062967922403770396)) (node (lf 204809) (lf 1513271053890756686) (lf 70927023611969) (lf 9150666047623862812768)) (node (lf 15100813469) (lf 105785658228184424664186958) (lf 3260747) (lf 5682227753418909384712)) (node (lf 130303739076749) (lf 1621361844068073572) (lf 131952938975276) (lf 936825693676109836))) (node (node (node (lf 1155205) (lf 8191201135623248773156) (lf 1155205) (lf 1155205)) (lf 141300197728417) (lf 2089207) (lf 9298023796645367906344)) (node (lf 2214830107) (lf 134155184283858) (lf 3318163) (lf 1112503466297262088)) (node (lf 88255274414894044227608580) (lf 70925010329633) (lf 3318163) (lf 8707556831907562078216)) (node (lf 1466515) (lf 13429788193594314358828) (lf 16107765872) (lf 8707863078881247084556))) (node (node (node (lf 106507) (lf 1062963868517138480) (lf 106507) (lf 106507)) (lf 1884360) (lf 114852675792889672658419772) (lf 6862999537914772619308)) (node (lf 4093878285) (lf 6376087579) (lf 3227925) (lf 1112503467907874848)) (node (lf 3288670217) (lf 123709890896033) (lf 1080947480969019403) (lf 990866690986606600)) (node (lf 4362543157) (lf 8657969261) (lf 900812294651707416) (lf 999883785980215322))) (node (node (node (lf 5704491033) (lf 9445732868219250393148) (lf 5704491033) (lf 5704491033)) (lf 15906513101) (lf 9335178535360133824700) (lf 9372026952319524274228)) (node (lf 990895282853224602) (lf 12839492374438441811996) (lf 3260709) (lf 122057803939888)) (node (lf 59926672416805) (lf 16443613413) (lf 131951596797976) (lf 8707863076682223829000)) (node (lf 1126003273486450842) (lf 8657969201) (lf 9298023787849274884120) (lf 8191093047033168429088)))) (node (node (node (node (lf 10872832132) (lf 9445723845626832846880) (lf 10872832132) (lf 10872832132)) (lf 139100905971869) (lf 8389566517) (lf 6862999535715749363752)) (node (lf 87971199107208) (lf 131956429430988) (lf 70926620958785) (lf 8855473108646722584676)) (node (lf 123708011454621) (lf 17114603743) (lf 3260753) (lf 6936606350433440595976)) (node (lf 62126769446957) (lf 893035) (lf 116560312827956) (lf 1152998479011119116))) (node (node (node (lf 1122313) (lf 8191291207615796346916) (lf 1122313) (lf 1122313)) (lf 140750441873568) (lf 140754200477940) (lf 1117002670025932840)) (node (lf 1946378253) (lf 1108007568553951382) (lf 3227913) (lf 98415686320140)) (node (lf 125905692598437) (lf 70925010313297) (lf 3244397) (lf 7674566185375712411656)) (node (lf 103916265447589) (lf 139104396091565) (lf 138553498501216) (lf 720660605996105754))) (node (node (node (lf 1206988890263601156) (lf 1153042459476590640) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1646729) (lf 141304224719085) (lf 9297996777246626889772)) (node (lf 88521223397517) (lf 14832853147) (lf 3162395) (lf 98417296932900)) (node (lf 11342741640) (lf 1013431976714698912) (lf 1080956277062393896) (lf 7674692286165279014920)) (node (lf 16711622837) (lf 925777) (lf 6641602569237720039448) (lf 8117414153830718210074))) (node (node (node (lf 10182981059645553180690) (lf 9445723872015111913552) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 1679501) (lf 140754603163894) (lf 9371954901322555981888)) (node (lf 1319063) (lf 121510733455517) (lf 3309873) (lf 936852088599216188)) (node (lf 33538124849165) (lf 1892455) (lf 98966515908636) (lf 6936669403027247153164)) (node (lf 68723839311931) (lf 17181843692) (lf 8855446045267516456984) (lf 936836688792387616))))))
set_option maxRecDepth 524288 in
private def p16252 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8c4c280b5002e26044c5c8331092018c26784ff02a20f840d3498592ee1e844c2883302ea21224c2c01702e2260601c8379074a0494288814b028e25f60ed81c4919f0b444c04899921601722aac0ad05ce0ba444c816e8a2309f41bb83c90856093a239c3c9085611ca272c2d911a90686157807c802f233c00b411580de030c05440178a221e8445a810110d203ec3ee82d70a221e84435811512fa1f7402c84e309ca13e4458817103122124419802d073e09a44c280170342155209ac45103ed005e00b8134931307544c3c08b003d261627285430c9d25f605a80df12fa1f724c1c42f06f9260619282f0926700b409b8933010525fe1248051011209524bec06f015125ee29382f092f302d445ac27f116925de0b888b092eb099c179497386ea0dec20e497181b20182476c02300b9233e080828b10d106f616b81bc8a9f05f447c453382fa1522288c5110a1f03ec29987dc88b3143c22c454d89921526014805e8a6704040de82d710d11446435817d1091142e02c88ec83db015c46741bd805214420d7c1af03d9029e02c80a68157016405540a980b202a20d6c1ad037904f6114813c80bb015c02e406180ae0182031c05700c5137628584dc8a2b153c28a44f38a9e13ca292c5490a49144e2a685128a2f153429942698a2e09a228ac51504d1144e289826892df129c22148cb8552232a0f5c43503d5229e21a88a6915310e4454447d886e11f2241c437090511fe21b847e888310d4220443f886a10fa03ac1b700e907160d881c4870310e41c0488d8876223215fc43b057d23c620888f08a23015c05f806f0a22018a4b6c03904f60ad44b5c37b049d25a623d86a692bb0b744ae4547806223ca29bc5370a8d0f4623d83d092cf11240b74961804a25824b2c28301da258e0178064898b142c26248b784f622da268c4d10a16148c1494961812e01124afc45505e5053604c833d022105160a6801b0289257616d841c8a8b003402144e18a9e1382276c54509d9256e0f0823892b313a4088495782ae01224aac4bd0993153c2644953827e057a4a8c099013e15da4a7c0390495253622a83b29297024c0f185e283ef06cc0fb494982ce09c226fc4df00fa15342694947813201124a2c1891161250e0c48941824a05ba49fc0d701b61eaa2a2c545098124f615882f083cf021c0f3493b8132012249cc331112924de1198349012a044249ac2f10a52146a499c36f055e093a29ec53d0a9e146a498c4bd09ab153c26a44bf8a9212fc024492f812a13344838110925b00e412744d78a92135a495c5e5040a17ba494c157124f025c024c02500912496092814892470e9c13849218752247248fc271123b0e9c20e491b89be1534273435185b20d4248cc52309e3142c27849178126009448ac06f00f50d5e13a83570535102e205841308ed242601a8908922704940a146338c6607ec31641e383c608e2488c32905e5243e00c80b2826b0dc409a490d831214e2481c035024a240a485c50b09a124260c4806a920f151427645298a9e14a2482c3470531240e0c4814292030d2c14c48ff81aa0bca296c52d0a8a147c14c48fd89a2142c291829891f70a0c076806491f3008c02f48f789fe148247ac51b0531239613288e491e7049400f48f188320e02477c023008d23b605c88d300de1442271c54509c523ae12f825691d3054c45248e7830e04940a348e591ba017a471c455030a03741d9889100c123862a1852e91bf06dc0da801e91bb22441d948db86720d1c40d47b386721eca451c02302ae228a27fc53709fd098e29185310522098c17848d991b2236c19683391111236e46c887f064a220a46cc32f068a0cec43d48d7850a01aa46ac2811135234e02b8029019601720f3c05300a2079c05048d18066092a467c02900c622441d845438a6e150a466c27f00d5232e04682be919306c40ee81c486a30d4418648c780be231614888c389a2142c29148c18a9212fa221c4350885154e15783068a97153c29e41f1835e07c2288c0a91126131a287c50f0a221542280c54b0a01141e2a98506917f031c39548bd83b60582281c0db0f0512e625c8502839306c40e448ad836207640e24505877a052226cc0c30ef512ee08684c90a9e13a20e5c4bb0a0a072a240c4370901070e0d881c2838f06c40e341ef835e07ba23cc54509b107060d881c088eb11e42048474811310ec04482a1057d108e21a8423115922ee214847708260df20f4c43503d122ae215847686db10d445540a388720db41c0409f8146073c04f41e983d2109422048b98cfe1a6c24e869c916f03b445ac03700c9223e0f381608a7300d444744b7896e14e2459c197050a00d4033444383ca110a1c3c037070d22be21a88ae916300dc13f8066915f07a422148ad83d211020f5c1eb088522ae0f5844091530d9c1c048a7884610fa452c02b02ea228e02f81a7114313242a784fa8283014c028808f03ce050244fc4cd113b1514296489b874a09c244cc129083913e629b84f88d4b00ac352805f80ae017a44bc3db07612256049810c9127153426f48918a8614dc267488f84f2019a352c135099613d62a484f48c9f0dc41d841418872075209dc13b0282007a1c3c27f04950e0e1c186a50722193a1c1c383070e194a446c089057d04f60eb81fb046904e609c813d003d) (q (ReplayFast.packedGroup 6 0x9220e5c037049d00f601e81ca8b3f0f4c14a45838a3e0a422bfc8c500b90a5e4b0886b052d11860dd85ca80cb0a24032442980be0246264851b00f30a241f3829280ef09ec1274065868e0a42025c42d0852012c21080650b1216941c985a280cb1184234846b10f206ec4b68846809711ac2348461085a10ac214804b0afe0a0c032802f049d019614188790ef2024441280ed00ca01e401a88470376167c03b856a812300941418879019a024c04884bd099213543f6457f88d6118423487bb0afe1de4011887901ae017426588c10d1115fe215842904f600cc12740798aca15fc03c85828d13025c04844bf897e132a048c14f0091012e234846100961de4048814f08d621e42158429009212f426486888fdb21e402e87bb0fda06ec423803513d3062403347ed8afe01ec073806f0fd91a2613d892d049e211c01080370f76035c331c17f00c5012e2158429009a012c126431f863e120232fc28301e201aa31fc3f307de214231dc6890c7e0e2431d4311850e0c42055c06f005227a4055465d836606c44f8465b81de089a32bc6570cc6196c0fd865e8caf195c32e82050cb1195e0ff820b0cad27ce0778467061527c6077823708ce08924f7c3eb0525138e271851e93db054c0dd813693d706d4094895c93d3138c2668062904f06140c18826907320e4427817f105d20e60bc817510711a3e0e684408d170a1c14b455182ae054c3a844b989721542344c39507161a3a31cc26f04d601ac00d816e835306a42a684fa872318e41c8868907261a421c8c391072a1a2a31cc63d0c7e0e3c31c49e787b20a524efc2b113bd27961cf82890a25278e1f9829493c305f41ed83b293bf03641e5889f05e1277646288d28a2b0b44143851486230cb4148430b861609ac18849db84f201924ecc3390521237646e806293af00cc37f411585aa04524eac19113a70e940b749d18562233a4e7c8c305292736136826b03e602cc00e816e9397146c4e4c4c9079700a406c805c87870f0c13683ca938f237c0ea49c584f609c2424c02b06e221224e1c44903ed270613988d092230b4448849bf85120f7c14949bd88a60c1a4dbc26f07890c2607182df061126d6485826292ff008c1d1c0d300b909a646782d104d10e861d183a1056a0acc20e4955812e01f2448c519051d21ae262852290d3008c4aa486788c60c1a424c3b11122017a404c8c300bd0b8e1b38256855b092412a82b3057d005e00b89790559011e006804683430b8c0d047dd85c60b842e4475f8506039c03247018702096a022c04500f9174e23d85d2889f0c34184842b088e1072022c00b008904ee03789b48273113c23f4017855a005c13f8037027604e403280f702061bfe12f897e8273005c404875f012604ec433809f109204e40ab80f70092130448389b689db13b408642e985d20b9c2e4c37306ee1072134c89d04d104ee156803704fe1bfc380813b04be0e1c1248257056a0acc1b3839992ba10740d0c3a904e104ee15689bd027504e642482ad006e09fc035875f004a055c02485c9097a057c26a8139027e01b40d0824e82771f74037875f004a005c04f8809012a21240ab8049097a130c26a84e1096e01f44da88690276057c2b3413b855a00dc13f82af049e0dbc00b8809012a0de443583ed07360e6421e82c706fe21b412d834f05760af42ec80750275079e0f3805092930b644a449bd81ce22d24ddc27f12110ab615686ff028300cc12f82550282095a44bc39f112d25ee16a89b50656224c4bd49b98f420bc24a3c42906f920ce14585128f431374298450b83162692156c7a1002e20243af802301320ab443380d3067a11c625d805c855b1e8400b880901961d7c00b88090f4202641568155009212f426488ec855b1e84419875f04f611c416f827105be20cc01c827b002e202404c8023019623b426584cd1182135c4838947001601f4157824f0a1601cc15682bb10d20cc4086450b8dfe1c041d4897288e31e8400b88090fba02e43af8099004601bc0798471055e01f426b84cb11d911c64b6803904f61bfc380824f06f20dd44ae850b04e20c241878869069e111c23849b7802e2024081810d065621a2285c01710121e8416b850a936b0b5c0544955819625544a349b3935e09c248dc91b021926c604f8564934301bc03e4571813e15c24c2c4c911a5014e0c888cc802f005c4c28053050a268401b806a9343005c0c88052917b0a140cb803500d5143e23c84cc813705d402f4053917a26c4287809b134200cc0ae8052934326c44d0450f917a26c43d08051006220cc42481750a1d26c612f88bc935f0e8c1d0841c934b0a044d24969887a25a24d6c431039102060dc8080935713fc0d349a992ba10741d189a784fa09c24d2c3c50792118c20249a3882e0afa4d0c017133b09f44ce499f803a051a4cec379129d266e0ba8151133522f63d0875f1092055c45e883302ea266e47c898f8996230449348bd8ebe212400b83790072263c0b88125029622f40a3495592aa01724ccc285005e06440334985930a097c019811300a126060c58980932f132403149958502118c1e0498d84fa097c1bc88d0930b005c4c2898b832222c20e2c1db086607124c2c75f130a02d400b87a1004626340c5898a9327131c031499180720de4127498f87c2228a4c6c75f0f42) (ReplayFast.packedGroup 6 0xeca528c39f07b20ec223ac0dd08e9264e05f8513132502ae16b80aa949f08cc08849fd851227f2526c0ef0615292e03c88c30135292626885488a270a2c2894a47812e030c03e49fd873e0f3a1dbc8e1076d22461ec8289112124560bd8455076d089e0c382268193115406482f2817702ec04981bb122918e604a8638808f011c098461187e605ec4fe41098212184202cc059148d287650e8078837f04940c381bf02950e5e1618396948f0b544f2407180e2007a521c34110b528ce01789e894570a4c514c8f7034d27a614189e882b305640ea40af811602ba501c35f0d0d25360bd894c93f71d9c00f49f985aa02f417849f7850628a24e6c9e50a31243e07382df061d18e6066811089bf024c09d80b700de137a035c18d03e603944e68639121e01aa289c0590a2502be057810493e708cc0d549f193f21a2a087c0d1021d27b601888de933f02fc06580d90f89006600c899e9393034406e8812938710e421d825a90470a244fb480990120a4a19fc327067e208a4e0c281078209bc18349a185120f7c147497b8e6204ec3b5451385ae144a485c1b7036602ca444c33506962222471c3a5078123460fb816e919b02fc02e42138296084c1e4468b866a1a2a135c26b04de0f22465c9cf00b922be140846d01de0d4244dc0bf014d0f4614583d088eb061423a488f805a27b22aac26f0aa902ae05f80aa9093060c4244879817a25ea43bc05711c521ce01189fa904f05f4413486d84e6290a428c18713e120ee1ac89f28427084c4e14811850628aa3d4c3a51405168e01b85a2839709fc0e547678876232a37fc28114650c3616f80e30619137626e85228c7f00dc46645c784be23422c1c2611381079e16e85c882270b7c074830e811302243b3858310da00cc13081130202079a089c5c710e618fc43b89d102261ea42e388730a62242c1e5463f822603643d445c78b0621b4044876704c20d5c2c1886d01121d9c2e2c2610066079a2c1c5c51022171c28d81010b05171e04487670b8a204408085c710e600cc13d86fe8b8f044c4e487a88b8b044c3d485b5942e0192089c1130112097c3b345a5868e2812089c0890ece00bc08980890ece16944b28873002e0ce42da810106b916960448767005e20442d28017068e16d41b2828312c60c042d145a581121d9c017811382261692271c11909c604ea2dcc2e5113512fe25f805e8b6f0a1c19382908b070c4443b4119850e0462165c2b9059504ee05b813a898b065c1e4426384c6131426e8044880f1474162c8c112ad04fe05b89a0811320ec00b808910f218fc09f84070b6d04fe41d8017011221e41f58583116200fc428840702ae163c0af813f115e170c2e383850b8a09442dc888f058a15da41dc83b10a1290e12e829c884b109421f483b82ae290c2c18089007e0ffc523890d1075291e0958a4582be163a521c08907b621e2520c36f112d160e3d48583002e022443c885107d628fe0be88a2936b060c4bcc05f0992146c385c28913dd160e3d4825d0b0620ec384c94f06ea0e0412b4583811228ec43c447385e20a1c123c89d0b0502260448873048e005c19c8473132220ec0aa88510baf28142cfc86b124d11ce0448873048e005c19c82af08e6098c26284dd004a025c022447388e625e43d44473811221cc12382fd802e0b9e19c83cb01b20ac44da424785fa0974044827d0e161c2450a83a502de09c413e845103ee0b9c2e48473048d0bf612e817110a20bf41e983bd070e228c3d442fd84ba09f414e408985fa09744ce883b10a205445208097007e057c2eb825509ca022217eca41147e0bf40ab885085fb005c3858709056a26bc13e827105ba1724493886b05b20bf443b83c1050e0cb42cf4a41932220ec0aa8a4113ea005c49388c10a3a0c442728876948328fc13e870b0e120ddc1b989af12ba09c251fc2db11a9264613e8990947b00cc12f8248826b06e405a807a816302c409a4119866a0a42028c2730066098414d811900a120ce168883294770dc40c1802b00be133c2a1835b873e0f541d8411380a2044c0f3429f86b60a7a51cc0d901ae1d82464c433119128de210843e884f119c18641df884e077c22041c383be109c0e14a3588ca0f1a519c46d078d28c60658062914306ac450806086db10941b64a2f806206fc0ac8142945b063432f4a2b81e2288a514c0e700d5289e0bc80dd00c1026e015809a807b2304494403b807600f2512c17313f901a60c68068944700d40c9806a912b033c44a4a21918214744824a1f90d60a6218cc25505720c620eec1dd0381287628e88c11275282e04a810c879b1484505853704ce0f3250dca17053128661498a17930a146a50ac0a304ad284e14180e712c5284644f8060941f06541d289f0941b273c1e54a0b8a32145c18d4a09864e1a2a503c237080926de13589b6849b00cc126447588aa0e7c46e4219843211d24f3c28913cd28161fc82989407062c4a0494f84e6253a500c289052527fe142819900d127f611681aa93f7034403149f98a7a0ec24fbc345052127d6139825d048d27c609281f302dd0d361a6829a91cb05f402f48c58342107244cc37306ee2574183486782fa2392423c08f057d2096139825d04911fb617987bb913214c2215c42b056d1a2616c834f10cd172e14088668b4b09e44b145a384fe))) (q (q (ReplayFast.packedGroup 6 0x21340be86ba8bdf17bc42640b183220e940338271003602c40b745ef8d12005c3b185ef0f4a1ac435c80fb1496228c41b817102fa21d41bc8125074a259c1e446bb8d1225e400b46b98d120f9c00b46b1901a1a2400b87630d5f055c50e45ef8ec6055c3578763101a22c43448017068e026402488c10a3a0a641f985ee8d5f22d405a8689002e1d8c45b886f04c7009419c809704c51aa620b837c8d131374426876302ae1aa434487a504ba0e1c4a9858a8d531a2445887a48d3b08cc0444689909a0f8412e868910ea267447488368d13213426e8763004609741f0817d073e239442484cf106e1a162a18a41129d19fe1cf89e08cfb09742d945f784ba0d5a2f7c19110e90ab613a8033055a023e04782548b9b061c4a045c181ba198a2dfc827107116ee0ba817d108516de1e580d914bd16ce12a8257011e268c1c045b192ba27122d7c2d1065a277a2d5c5c704be0b8c25045a986de072a2d0c2e504e116760cc865e84c70ac41314589874227122c2c8a904ad01a607880688aff0e7c1ed894c8943171c4c18a3c863b0a6c18e8254893b031c476449b8046018a24ac0e51445124e1408688876b25d41da448d891a124c33e84950d39124e24984a10d09123624e849b091a19fa2b9c7a301861dfa286c3790072051a0acc031028e01c40ac4343818e0172154c343149d0236154808d00e9141e0aa81530d61116607589fe83a706ec31440e381c6242a01dc03b0a1904f613f80df12c5008601088de813b07340da81b10a0d01060068040804300e4019803700421aa43578a4b0d61008601c8033006e07340d8809d00421af4237815b0d7e1b040a881bb0b1102860dd8618804311fc010805f0996230401c8929027a1b7a04ec6fb006e1b1c01c899b0dcd02460e681d3014202442b986db14921ae446f80390dce056c04e815108b115ce050857302fa15fc2a6c54d0a3515fe03c80a08ae70284048828d036e073436383f314921aa420886bd02b60544200858e8a0f05840a14411839a10440e98039138d02462378090882b120c2564091836e02840d987a901221b0452586e081230284048822d039a08e420a80a1012208b40d781cd04720efc05083e70b6111fe0b881ae81230244237c18f035f06d40d989d281231b4405081b70d7605e40d7809100c1116604c8566883706344584415836606c41fac59d0b5208142d943b9836a06cc4ea4203806e065c101423f84ce0bd2112c02f11bd080e0da81b106f2052a0f8c02b136906be05a80d9017e1b6448586c8827b0554493412f8b6e146c29480cf13a10296014857e8143028437b86cf036e046435f40a1814a1bd4367840f039a106c0e982b701420ac404a8572814b029436781cd069e08fc37e8095025e029436781cd03a6028419181b3036204f437481af044a03c435f83f5143506be191830308da1bec1f78a1b116a1afa09ec1b3036208c449585ef0bee080c18185cc825f1b3c0e681d30362028404a856a814b1b3c0db80a5068e1afc367812f016a08ac49788d2825f161406980b90dea242c36540a58d9e06dc35f81b30362294c37485af08b21bd41a080d30b5616842c2822903e216fc110812f077204f42868507014a06ba1dcc415081e06d40d9848508de0ee40b7412f8d9e116437a8341036e1afc069858514a61ba42d781f10b7e08842ca81b10b4206d42dd812f0dbe052c0188a6e83e306c42d081b30b5608a435f86cf0dea034c2c2841503e211fc09e41f1888a143428381f1014b029407a44598d9e06dc35f8a530b5e1ba40d981b105da0d1c2d585a11202111420f85c108b204f22e0c41508ff1214245847f0b8124062df846708da1bf437d89850a3624022d7c3470b5d294e36781b70d7e06cc0d880d114e216a42ce85af040208141a5834100c216cc37e86f5099e118c2a18a530df529c63678347036606c42d581fb0b4106de0da81b7006e007a537c6cf039a074c358809d012615d246bc19911ad242e16f890a942b055402449fb84aa003e50a89fa8013002400789e489db13b40244a6381aa298a165c37f071a0b2c12d4a6d81ea15921b5c36b070121fe43f832b110528661448a1894d707ec085489f913e0bda4bcc02312f1230e4618a0094a32944534c5430a4226fa4dec27b12da00e403b836f06ea0ebc4ae89bc94cf0d0450641e785b6079a18dc13b05ae0c6a346c3a5134d0c2e346830a8b2314f43a241dd8b2207742b44a6581b6298e22a82f6946310b40e445c5805228c226ec0510b8901ee1a38095051e137403d4a6181b225c452fc89f13a1292601988de8cc700ac331451f8a3e28224eec06f00f5247614483df149122fe014897880f700b406681bb00f514f61a389dc8a6b14f4528431b89c214d418d44f788f213da3efc0bf0fbd226e0698a5e810f021c082488980de226a397c34111111a461a1887a8d1b0b7c079465b917e034c05c87328c7718ec348868d071a18f2235c0d7017e1cba22ec2d505e902ce03980b2808304c4005804100f5007616f80ef03e6196c059845d08d60074039891d02dd259e4b388d094bf02e43f44a5d903a031c3e44a1788da0a041e448bf917e1d02238c0b908e1046650b811892030fbc4804a5b93fa296629b85210e15295e16882ee939b27343854a5584ce0bba259c435086e12ca529c39f07b2) (ReplayFast.packedGroup 6 0x11c1dfc3bd0ddd011e02383bd80420eac2004385899a22741714047808e1002108c02911b9011e2dd83d3036623c41dc846f035e1ea400b83bf077a1b8c2e181a5070a292427d84c90d8600ac35a80630422011a1c2c6370c96194425383850ca9170e0d981b10c6606cc0d881ff0416187a2ddc4030756008438986ef039a06cc0d8846f035e08ec00b83bf045e188431782050c6d14161d58021036a06c40a781530dc600c428281428b5b03ac45a45a7804620222b9c5a703f616b21ddc377077515c63ab80d90e390e2640183891001143e05f87d689b3267c26c8783016e1e2226cc0cf09b1140e061877c89fb226c52e438b80520e2a25fc5bb0f6a05dc3c844ad85be0b6c03a4499805e197a238c71d02aa1e321ccc27d049d0e2e06c83cb0a1e02121c4c32b064e1ffa1c1c32d11b50d5e06b80de86071ccc39180c50ec10966181825901b21f7a12cc3030ae5028e0518258863310d421b84ac8607035c0608502855b0e241c186a307161a82130c26102f2061443042618f3605ec3db41eb804a0ac452340df83d61ff40a0875304c222dc45a884b016a037c3e8802500de025c158807d06ae134a130c7950606005c15685ef050e0cb413080a4860707ac3fe83030bee212a181c795055a16dc2f742ad83d604043fe429d84ba0a6a130c4fd017e1f420f5c29d0bde07ac3ca8261002e0d1c0a081030ea61f4404c802308e10a760f5879504c2046400b426184c20a74425810704ba0ab404a857084c30a74130884a83d70a74425827b116a00dc0f5825d104a0c0414d41eb802e0d1c14e884b116a039c3e88095116200dc0a081ea85e30b640b389c483d7005c14e884b020e1bac3748753013e1ac42ba85ef069e0c0c1808089047a15ec03b856f093207ac2018576853b1914178829d0f2a0e643a985ef05160c621ccc5c307310bc62e184be853b19142f782d10656170c00b8279053a0f4c45a88b10b460e1c05a817103220abc1b78065073e0bc447083b08c930f7421e86a68c8b19143ca864901a6170c00b84dd0ea625fc19e84cd113a24f2324c2d502061f42322c2ed020e22d408180f68b87170c45a80b50282098c3a945c385ce1e5218ac315079916d61a385fe8b07248c0e244fd8bde0cb414381410ea60a4428d84c901f623b406587fc8897097426f443f887e229c21083c0826f00bc0334133889611f2002c1bb0009011e01384fb09fa13cc4608046800b04dc0028132882f11444684413876a20ac0ab874c876b054c0aa8756871f105c20982ea871b14a42a583b487170e2c324438987120e3432383850c990e361c9838d0d3d0e261ca8389071e19121ddc7dd13650d363ee89b683d71f741dd89a6817b02f449c405193ca2242026c05110be07ac13d86bb009901460f5804d069a014442c434d8daa01341a6810110c50d360f5825f009a07ac4b2885f069a2164193813d0fb60b5445a80b50b460abc17883658a4e0d5e4498114869b07ac028804c83d701340f5834d06ca0d5c42f41eb90b2160c0f5879e8b070d9442f88b700990d961a683650f3e137e2c2838686cb013408085b710c50d361a6875d06ca1e7c45a804d016a03b4131885e87ff037c484436584ba21640f5c04d03d6218c143832d014a02fc07d87da83d70404026c1eb009a0d3612e885883d70d3426e81ea869b201c3ae80930ae107ae42c804d809a1e7c2da880680f703a44d8404d809a21b40268037104a01ec3ae8807009a00dc15781eb0ebe1f6c26f886304c309741a641eb855e0f4c403804d116205c442f833d04ba0e1c1b783bd10ca0e7c1d88541113a298c368407b809a09fc130829d116201342c183bd07fd01364038859080a0f7c03d885f06820d9404a82b10bfe1a1c349809f009a07ac12086430d2e0e4c2e1407b90b2201c01b875f0fb601bc45a80f101120f7c14488b100f6062441845358a6a279a36ac2e70f3d1b460c680888cd7132c334c8c109ae0112251c20f040e19a2104c4a3090107f60fe820d041219aa367c8a904b11b2e1b989a881630a1405846c984fe258a02ac03304be0152360c15702a61d2235dc10113ad1ae601488cc89bf009426f433f86820cfa1a6c2750699050652481408cfb024436a444f80421c421e6c28b079901160128044838b09bc227414785ba112c13840658d72019433e81c50ae101960a3867d070e00dc032801704e6092421789db01da0adc15082548cfb019425fc25d002d051e35c8765109e1e9c011814702ae071425f437b820219f20e2c6b9012e1d920a3c065002e09cc0b885bf007204941bd824f028e07140a5437b80ca005c2df803904e61c1c382837b06ea097412a882513f60a8446246b980ca0e6626e801685c70ce449e40658d7209ec0328765147a0acc15a87070e0a171c12f82e307311ae603287650d721e9c12f85a304fe095415086c880cb1b0435d8065101d1b0635d880f01321474460804902ae213a35dc6c10f4e1b2c3b286bb10e222d405a82628d97040436586c10f4d1b2e13f89d68d9328f42e3842f056d1b0635c86bb8d7604042f746bb850e0cb4148851b099222dc3d3827b0626275c3b2802301f623343f046b985ce21c2358c13b066a02dc049891a8d130f644fe431985a225fc19584c70a2e0c622f7c5ef0e0605022f7c7630bde09fc3d2827d10ea)) (q (ReplayFast.packedGroup 6 0x246431c42318b3e013411880de8b9b0a0c2e1c2d904e116ee22a88fe8b6706ec00145a9845a18e22cfc22d0d39162e19f881e8a3f0fac327450f937e146c2948472882f105c0b7450d85a20c9c179889d0a3d141e1418949026d1416035873c8a070b9c3c244c581ba257a042c103022a028203fc35f0b79000e042800300fd12e613d84c4894700a400c8062836b06d412d445784be0952224c15702aa20b21dfc20b077d111611b84b483eb06040fa44278892250a1dfc41f077e12e422b423981ca235a0e8c1d104710ea60e7816083df111411481ff03dd0e4607784268407080c1c8426d841a128a0edc19503b501a6141806880830a9c1d4400180020102071c02913250076071801c838b09b40e240bb804e02ea27ec173111d0efe0eb83be89a310cc0e44013802604c21ddc27d0775030e3c080c30f55131616c82b505660962239c2d501860b8a14fc27707fa0a7a044c08902f201321dbc5a3070e0abc1b783b705e90d461a885030f31064e0c9863e889704940c38a2e8877200419c87fe823b04740f1443989a2018212cc1a1123d094e11680d11141006600c80bf04b2050423583510196028405a87310e5a0fe40148253115e1cd4143846d0d5a1aac404817100be2352129c7310e6e0fac396817d10120a1c433827b04a61cd2213c359084d026e4e7809a880f120c25743c187e605f4404437b914e109403b4351817e036400c873304b21f8c12f802906a21f541bd87e9133a292c3e7437b8faa230c472435187f21f5212cc0bf01960dec050425388a60d42109c3a5031e1bfa0c5c43b0872094a040c18b0425017e0f3826a8033006405f805f0fa6020406580bf0bee028202fc019019602fc050837b0052055c49384bd099223943f3805f02e2084c1e0403d807a132a040c019017e036414287e28033096448e817101ae02fc06580a1028a025c01482890fa200643ec88af0a1e0cb4148851b0a3a135446089610092002c0a78081142a1f2a00cc171012e1c2c0c1851d0f96230401c81250092007c0a7808d003222a412d4145812e101c03c408193220de415780810289106601e851c84b302fc06c805b04b21f544cd87cf00520a241f3880902e205f40ed87e887831f4c0ba87cc877b099c1d743a98642211a1c2c32705a211ca151c27f0b550a16139825d078107d60bb80de83d70e94142827082b3249c49881ea80e705c40ba817d02f2056436e80650ff21b6c0928073006228bc4c4407382fa05640bc806502ea1fe40398039037e0584473407382fa05640bc806502ea1fe40fa86db0dba01cc01c827312e6097441282a10546094c19dc36b04e101ce0ba817d02b21fe440b807302fa05640bc806502ea1fe40fa86db0dba25ca0fac3a903ea1732039c039024a0cec00f881d00e6028427e82d5070a1ae219dc039056609ec00f807301421ae426588c1147a24a43a2415982ea05c40ac83a5035e0cec1bc837306ee1b343f983bd0b621fd21dec3f9035e0e944d383790d9a1f741de87f688230c9c50643bd9396282219dc15905fb22a41de415982e205d40bc8411074a0bf43fa8159079209dc17387f282b30bf40ba817102f210440ac87f508ca1fec229802901b20cec050805d099a227448881030fed0cee06c802905aa0cec3f642fd82e205d40bc841102b2076e507821282b30e9440587f102b20f2413b82fc82b31b4c1d2812512ce04940d780390a1a052c0ed815902c1104614083a50792285c23487f100720494286897d029502863df80a102e210643e4817d082110663df80a102e2084c3de8175082322c43bd43b188ca1012109c3a504fa1ea409283790072084a006c6a5001a23ba050c0a10f8609743df84110f920fb41d8877b073e1064395854f1092133c34287bc8833028426e87c2882302843e184dd0f7e1cac12e899d02be055c2c5440f85661b2a1d8c0a108961f0a050c7bf07f210443de815301420bc65148a048143103c20c827f08221ef43df83f905e2057c05087c906e20cb43e382d904e20e7453483b08143106401b87bf08221ef40a981910b3a0e9428887c103920282178c27f026e0cb417887c6894b24d414744198ef61efc2088a4b0f7910463df83f9118610442a4877a882309fc208872b031204da208c2890f7e055c1fc859f0525103e19c87c4814b035c05243c1863a16ca084c1090bb90efe20f820b03590e4645e828306f226441d0830509890d0e15785a8847703c44ff41fb85aa277a0dac37f0d1106ce01181b18686056e26584d7028701bc0f54047808e104436f4047949204ac20c840f02860df41d580210dde09740e6815b008e06c4478863a8363103c3474143825607340ad8047081e050c1b880210dde097422083908287141c09581cd02b6011c0d981b10c62189c0a180210df61bbc13b83a508de0f0437481fb0c6a08ec25288f10559050e09581cd02b6141c02383d50c8d011e0238171035e06d40238171039a0efc37d818302861b7a1dfc1b5008e05c40e6817d02ea050c37341b5808e05c40e681b5077e1af40a1c14313da05821dfc977008d06d60238171035e011c0b881b511621b1a0dac04702e205dc45886be828706d40d880390285011e02388f1077b097412b4047808e07345248160808f0ef41df80470a0a055c35a4505877e011c2828400808f) (ReplayFast.packedGroup 6 0x26e40a1444f827a064e0ab8193124d04f609e872084db049407d826c889b0f6c1268200889306ec41e440d81ba1122126c3e300ab097c12a8055054210341264055911a0152224ca11098911161ac84670889103620686a8888f025c2ff44298312178a205c15f0c6e027c04a85dc87ff09fc19fca3d067e171a1dbc00f07b6027c2bb8095012e1cfa194c9c311be007c4ae876704cb09c41b5825a84c30b44192845505dd07c60668460827b05f409e41ed87b615da09eca610ed1042619485bc81d7248413840c985621eaa009c0130212218409e81ed03e222dc430885b03e209fc1f5833904c203ac2f788f50a5203241ff87d684c31d640af84490c86045c45a41f187d61d644a8880283db1d641f586f9008e01343cd802303e220b40f6826110b6049c1ac85ef0c6a23e440480d7012e133c26582650a86230426b89bd055e0112130c2e70f3507b63cd8a19100504f643083eb04c207b445a813d116e16b405a87d71162216c2f782d502e2115412f83b683db09fc43083eb1006097c51e82a303da20442f78347019a1a1c180861484c31e6c0f883e3105907b612f83eb081504260a08013021225141fc81ec8213004c22381410eee113c4458109089a1edc0118715137e10a428d82610992019407d81270fd61274443444d8eee1edc011884502ea10a2223c447128a004c1f9814103d9111e009844700720fcc092801f0ece096c1bf8a5a888f0504009810907e6123c0af863d089a1ee43c9817706e21874323819b048220ec3d98446889b05f40f889790e9d0f8e12f85470ece0952084c013021220840a084568213004c084844c83db057c247858e83d30e1c2d181ab84ae0d9c4c1410983da04241f983e2821307b41a3810907e60a6429184f10356204423b41ab87e607a2084c15f091e0d1c01b83f30532148427f86110c8617bc1af865f01e205c40d5809f0211123e22481530e9d11f601b89fa83db09fc1f9825f147a171c2d5842f0a8e0624152866503da0ada23bc5a90bdd115e3578776889b004c22683f90f6e2864410444d8026003c226817d117d11363c586af0e49111e0bb842786e214d2007c25f0066003c22b440b8712280a1f1c743013e025c2bb42f5813e094e04a857683db05c40bd84990bdd07a61af83830b7906e61598920834b027c2ff41499242271203bc0830f420bd2009c01310aa22044418077006e01a447d83e310aa17bc0bd83ed10aa17bc40a822d04f6062409b866112961daa03bc39f04f621541f687ad02fa28ec41f8039081617bc0a4881506b2035c01481ed11ba018c1b78453099e132c03b830d09fe135c15787e500de020c0dc820b124a053c0d241498bde28ec41f896d007205f41f6822d04a603440a78061099e04942a1835b06de01dc0a485bb115a02542fa412788ce25b401c827b046e0e4441d835905ba0b6c4ae84b512e6049c0ef81e90291102e42a87ad147620fc0be83ed030e165a1f1c881107e0dc40a985ef02f60fb440a822d035613cc27d401390f6215444083ed0026113420585ef08ee1eb413f83e3107e22ec0a983710c8e12840af43e39102215443d85ef08ee1eb401b827f07c6111c2134477873e0fb443b444d9102106c226401390f6215444083ed08ee09fc01b841b0bde11540bd857f0cce14fc26b84f50312004c41f44779102113642a87ad02fa0fb40a088a30ed50f8e23b88ab12d50f3623d83cc87a311ec1ee83cd865e0ae624284810d3504ce099847d089a09c2133c3e306660a2c23d85210a320f3429b851706fe0f4412d8267057112362a682948403057c31b858e81c3123410080e1093e125c35340e184021234341848f0d0102ce07080b286bb23641ae8200882f03b445e411f860e047c187408582020212137c26f082d0d2e0ed898084a705e4129433f84821612194c34b067e0ca4348881489231a5c24886988697162c43f881886530cdc1948812867f0d2c19f833310350e261c483351485122e34d8699091619ea248c4870d350fd649f801684db023400f422b87ea15cc0ff820b0b35080624688b90d2e124433d41fd83fa195c136866f040219e20fec22b03fa195a2c5c72f0b15193e39d813b0e591936242835c88ff05c423f805e8baf0cb42eb4317924e21ac41142b985720c5a087c22d021d13f60ba81bc89e713cc27e464b82ba20ac0bc883482bb05fc325405580aa05740e782be8c9705d406f44a585a2036c25246458036014a0acc06f02b111c6238863b82a61c6a31cc6c101bd18de31b875502a61d2a155c01f055601d231bc15702aa20a2238c15708e106fe0df81d4830b06142a44635830a05f406f43af81f60062106c3af041a18e2319c32714ad032616a80c88a170e8428544af8a36132429940c180de0304041443785be0e4221ac1bb01ae000a1e1c17d07e610e21e0c029078107460bd87488027054c009419790220a3445e899106f2065c1018301060a10d421b81d1078612bc20243c5878a0ec61d883c8832726ac26140eb81d6064a009c02d01b605cc0dd801302e606ec49944318862072a123c339048e11ca317ca2d00ca18bc512463188aa29544a6462f91ee24121dec3bd08970d0c531407180620494225807103a916ee47388c912490ef622a83bd0b75189e1d2818f142d07d60b8865f03e9167e1f3822d0532)))) (q (q (ReplayFast.packedGroup 6 0x27c03d83eb0d1611f428d85210a3a138425b88c10a4a193c04c80490596181412885fb0232072c2fc836f072d04661578241059a0e4c301407b801a0024009807f00aa013404e8141013e03b4196803704fe039c16f89f704e205c41ce83eb0d1627c428e836f06e2230429281cb055e01ec04c804907260b3203dc747012a204403d85d081db0cb414381410e760a4428e88c1012e28544a287ee813b1ffc0a08755013a1f4c09d80b71126139c49c409d8ffe1d5404c827f013e02742338811022620a40f4815f0c6e09041b885da813b039c06f80cd07aa174203dc0cd01bd0156006807f002601541c4835f00f60504097875701320fac0d2407b86be0e2440082d107d60a8202ac00d00fe004c3ff885306560d7c0a087ff0eaa026404f8574808b26ec02a400f80d6037a006c0ff001301fc03d8009001a1e140078044801b0024009807b00fe003c08c832d050e1cec0118311118e14840c185370fde00e4092801f0ece06d2004c07b00260a1c006807f009a093404e832d01860f643cc828f05a21464004871d07b20a5a04ec00d00fe013404e80c388ce08dc1ac84b104f60e4416e8482813b093403d801300fe16bc3ab83110a3613241d788ec80f7003403f80130f2e02743ff800f0eaa030c06588d30126131c449813b00f61f4a061c09d002601fc00787550ffe1e5c42980d312fe13344838938813b01fc006804d002602740918852813b0b443cb832513bd003603f800d0025011638e83eb12a10036022800d013a0a1c196871d0522147429288c10a4214dc1f58097124e0e7c16583ce813b0a1c19683eb0c6a1232022c00d013a037c13d8045065a171c1b7853503020f8c3c64045850e037c19680a4801b02743cb81410c6a037c3aa88f90996135c46084cf0a8609ec00680d7012e0114157892d06de0d6a006c75511f2132c46088290c6e0dc4006409d81da037c04e879908aa0fac061409d850e037c31a809d07d6169c126875681db1e5c31a80df10a60b44192840c81d70f5423a409d8c6a0b44193840c81370cc42d440839022167c032407f80fe0ffc03f809d01d6020c00980ed065a0f9c04d87450b4a148c2788745013e16a404a80651022057c2a885dc81db0f9c076827f065a026c3bc83591212074204ec0eb0026020c04e83f902c507460af85510c85058e196835f013e17fc04b80950e89027607f807e8137106414c407f849a020c075807f07ce026c01c896d04f6049400f8329130e12b4491407f849a03ac041807f02c6004c1fc8065050e0a5428d851d0992230404e87b50ee605e447c409d80ca289c0e8409b82be15442c7407f82c6020c04d83f900fd026e04183f90106004c1438163052a147446080eb03a2026c04e8a0d108507464948726813b00e404e41bf807209b20b1c083065a004a075c0eb037e09fc2e3825f00aa151c3b386ce81d70a940b18201037e00dc0418013055628b4075817703a103ae196809107e6270c29a836f039603ac2de42ab8026020c0df820102c60a94196815f01220fcc143815713c6190c290851d096e23044e18049055603ae13f82b3056a0be407542ab839619041b782c907350a960df88b702c708040df8083002603fc1f9828702be0e0c1af85610ac60a3c321851b08260e7c28a40ff806e09fc07d88b102ce03fc0b182ab04e1089e48a83430c6108064a281bf849a020c009822704020fcc0df82a385ea1c620dfc287065a06fa113c083044e004c100872902ae175a100c0130402020a113c0830026089c10083f302be11c41518359065a190a151c28707e60a4c29084ff0aba157c19681a7097e0b4402842278072020c1f98013050e089c1ac8293065a15842b18125003e1d9c34a825b06fe0c544e642278106004c14382a30646278c28e88c1061a0a94191830d050e278c28d852907e60db4168828705620b8c2398633094a02d438b84530e3e07cc11b822686db0a1c19181bf8832278a04ec187013a270c136825b1152239c1d481be861b0a1c25789e28547020c1f98013050e0a4c28e88c104020a8c152c9290e450a8e1f9832705a20a862b085631399080614383c08187036c28640838026020c0618201054a0a8415142a58106004c06182010542205c1f0840a8543050418640a3854a0a84051801e861b205c3b6827f02ae0cc404c8049097a130426a8907061a21f440885a9002d0c3604c8025056204fc2d487e7092a0192100c0c307fe030c0418013040222dc43e876d108205440af8325116a045c2c64201928a030e061800f07c20802091c35901de08dc222883b06da048a09ec15f0b0d030e0418013018604f2102c5a90052265c274413d8f5e205c007876d02ae24ec2608907019624e2061c083110a030c43e87af0156005c0bc80d7024e0f8c3b6412782ae03264c7849a8187020c00985b70f5d020e1ed844d128a020a055c65d046e0d6425981268107030c226824d076e032400b817b0106064c390408380260edc126844d0186032400b803d0ede0d6409286b50d6e035c0bd802900c6132c26b84cf0a8609ec01c801f00da0e7c33f89bd08a60abc18680830e62081405540c9819200f43b786b70d6a049a064c6c30f621b14093403d807a153a061c013076e093409e80c3147e1eaa061c13d05a2113c0be832501f61e0406180c908af) (q (ReplayFast.packedGroup 6 0x23e0a2800a810303ec040405987ce002a022c28d07a60fec03f400f86720862006c08f0209002e005800f0eae003402281970eb60f6440888b70e7600dc13d828d01c210041a3809f012a17fc1a78134808b002c022875b0016003c3ab800d008e1acc0da4045801e002c3ab800d006e1d1c0fa88b70e760d1c213400d8016003c3ab828d008e0a24006896d02da1d6c20089ef008a04243ac40458d6603b2006c00b05121c74359800f0eae0a340238747001a1d6c0b5875907be00ac19688091196057405a846d035100360058a3b0e39002e006804500b2065c408803711f609fc146840107be03840058097013e059c40240e188020024242837b02660d8c11e80e08017016404b827f0e16146c28e84d5118201240a7800a82cf04d41a785b4826b08f411885f480172584012800b121204d44814059806e23ec02389c300b2059c0dac0370b3a0e940c8805311aa14444f5826e82cf07a441781b51009016601b88fb04fe0a341d5805901bf1004004848506f604cc1b180e1145a08f202cc037051a0eac1ef840111f6025c04f804705b20eac4e1803704fe28b425c892301be07cc0e589470bd60dbc304820f14a10116006800f008a0164459885c80b30a341d5870b0802016442d810984ce002202cc70b0a3a149446083df020220041a3809900920b2c52d4045905603fc0848099100100361468047043601140b6800d02ce01620b6c9c306f2142c4c84059851a0f7c2008861003b070c500400d8436011414683ab080205b400680591386011c4bc870b0c6a146c13384c911da234c00c801d1005016602c870a82db086c0228167938625b4076c04705b227141b580c6808b086c022816702da270c023828901da0f7c2d382930a36132447680b5035211b41ab41a984f611fc2c4830e82db0a34417840103820032076c78d0f360cb404b80ec808b059c146804702d60114417416b85b227141b5825b0576270c13d83a1077626bc2498469080a238a0b3c16707560a34200800d03522804133816b06e220b20b5c3ab03522804528826700b2060c416416793860eac13d828d008e0b644e2840102be0dac12b825b05760af412c81d502ce05b40b58243055a077c21081e503fa088c06f416b82d6007c08180748437003c3cc89bf0a36132447688d306a203ec4004197882e065a08ec053023908361cf83d9068e279c29a851b0a46152c278820c84330cb43b84201860610e20f9c1c9056a10c2053ca6b014d073e0dd85de81db0f7c07641c182aa0c5a0dac3df144228520d2ca59036903b650f8a14818f0b6413d82590576096a022c0970211003e02280c7001e143c396400f81f61cec19c80ed0eb60f644f3851b0a52152c1de800e81db011c3598052818f011438e828901da1d6c1ec81a50382031c39641c181fa299c39d41a58eb60f6414484110eb103b62d7875904fa0ce42dc81fb0e590166133879a808b0a340e78045034a07041ef8401013e025c1448559051e14640768059040103b6076880483d3026440241c183d20a3402281c11386011c0e381f2840303b405041f3808e04720f4c1cf008a0bb407a84d903b3027c04b856483830bb40e7828d07120d7c0ec827f03820f7c2008009090a04cc0f48443146e122a0f4c009090a0d7c1ae8491047a086410d863e83830bb402281cf03b209fc146835f0712027c04b89a10a3a23042928049029e07a40cc81c1059617f20f4c2ed01be03dc06d81e8808b040c02241a585da0a340d24045839e0bb4146838903e60f7c2008045090a0d8404f844683e7011c4e1805303b107a604f88bd0b9e183c04c81550fdd014e01b805303220e940f585110aa907660e7828d05da0e241af809f0aea026428141cf81fe073a075c02301d5073e07d82ed06a2098a0e3c27d074a063c346834d0fba0ec2040c27d01020e940c7868d071e0e0412d82a7057e0bac0e7840908b611440e383c7140e088a0e8c68d038b0e3c02087008387099c00641c186d622a41e241a9851a0f4c1f78008834b0d0421d411d83220472091c64d0b79031e16a80c70245058e1738289048e1c5a09dc52d08e504be23980a082530ac406d838482470ce402b83d90512014400388ca823b00dc1d2851104fe269c0d082e104de04a44e1841c82370ba4135411993f21e8409f4109937e21ac50a40ed868226fc29184f11129030e20283610211013e4ad811d009d02f60bc817b0f5d02ce13d8436814b115426784cd0a86227411f894c814705e40be8064813b07240e181c103b21024203407b82f206a202ac33313c500760c380ef05be07cc0598851003a0e9c08d81c48097018426785430afd004e13e803304be28f42e3837701460ada004c01300fe002442b800d01fe201402284e30fb10116004807f0026215c00680ff100a0154022875b05060cd407382df013e271403d81cb061e0da4025894506f901ee402809910ae0f7c23e82990a3a230429281190091011627187d901ce011202ac85701fe2014143885d04fe05043ad809913b2147429188c109e202f43ec8a15105e125406f80d504c50036009807f0012215c143879d001a14f4402400d801201fc0268013001a215c196879d050e030c05280de801b002403f88570026217419382d113be1e72004c01300fe00240068055009a02740a080ed065a) (ReplayFast.packedGroup 6 0x23e426584d700720ac4129801b80da23ca000c001003603fc0c5401b802e010c0488287036a03ec01380db08aa006c08d4043828203fc00b81e900f207942bf8097056214fc26b823e8003005c0a0805b0b7e0864060802903520414040821b00c6054404b84cf099613e446084d70002010a060c05b043200a42df80170282018c2678543026215fc0608090826300a402d80c1037d02c61a5815b026202c403c4131826202c40c54131828204c405881e48263009c00b80b100b205cc0a88097056206ec11f84db08f213e426085450261056e00b8141074a056c0408091011e03740bc80610996135c13e825114c208da0adc3a5002e05040bf827d02b607c408281230b42298410541f180b6086400b817f052a016c00b85c10996135c04b82b1047d056e01580170282056c08285c1056207c20adc05b0432005c0bf815b052b049c0d4415b802e056c2e04071830e01c407a84010c250a4e00b80f9045a16040f18564846306a40bb8080835700dc11881aa8523055c0ac401b8562006a147c3d307e200220d8c1b1025d0a360d9811a85130364158889f12e10a1e0a080c6841705040b1414d867a0ac406784bd098214a426a890705ee000c105814c83db10040f642658a521154225838c82230ac4067833d012a277c1c583cb04ca0b4c266812b120e22741548111077e0bda138c0cf04c614ca136c35f0aea05b6198833d02d903c614180f11022251c187426b89760182132c2ed04c9099e035811a84cb06fc015818907461334483833d01a6282a131c4cd120e0cf450541c9935a072421981ca84b31eec467407f87a60f9403f425381b60892128c1430251013e10b804e81c300fc0704225804a2552007c225001d01c64f68070849b0c4c1e8424b85aa050c3d082ee835709cc12e88250356092a121c45d024503061588017048605fc0dd84cb14c2135c11f80c1012e091e09180fd02c5090e10c8663002d08fe10c85b3002d088e1eb847b044507c60dd84cb09ae0302073c0e7002e07c414181c9085a10cc48742378b42030a0e7c095039d08c612e8708844f077c2118912844704cc30540bd8b460c0445a400b801602f210dc00b0891086600583f4841f002c31b420d80162722100c00b12f507f600586b483ef002c35b41f580161c3a00bc00b002d07a600587ae83cb002c39041d580161e1a0e8c00b0f01071600587b08387002c36b41c180161db20dfc00b108106de0058816836b002c42b41a98016214a0d2c00b0de1068600586ec832f002c379418b80161eaa0c4c00b10f905be005870c82db002c43d416b80161eb20b3c00b1029058e005876a829f002c42a414580161ffa09dc00b102504be00587e68253002c3e6412380161cc208dc00b0fa50416005876881db002c3b740df80161cfa063c00b0ea9030e005883e8123002c414408f80161d2a041c00b0fe50206005883c80f3002c3c7407780161b8a032c00b0dc90166005879680ab002c362405188f60ae2022c3dd12d100d621e847b0c2d00761588a64803706ec16a806f00ed002e0a0800a801f097c12a82bb11d6062c13f83870b460d9c21788c480170a2401a801b07560a3400e810106460114048800f011e006c4e181a502060c8415d800b016a196c13d85831389002e00583c3003500d6005800f003605f42a4800b00360fcc47e401d868a014a007c035001e023c392800b00360eac146840100390116047832d068e1d0a007c27f006e006c1d5828d0802003c45b80de801f0a3400d83ab0016023c1f9800f00a900d60478045051a002c00d83f3075610041cf807914b6146c1bf854b04b600d438d81bf0545011608081b7006e270c047801b00a217341ce89bf0a36152c01a84b9145a01140e587490e720dbc1064051851a006c1d5800b0802040413f8037011e0fcc02c8741073e01e41a3851b0a46152c27880350e9a049400f809f012a16a42ab85590ec2014403582cf011a099202cc101011e006c00583f30672281428d85290a96089c02c8505025d0166080800b00360fcc04f828d075610041294035801600d400d405582460022029c4010011011616c896d036e270c14189230702031a00ec01d001100d60bb851e804300d40c48125020a007a00ec28904ce015200dc08f0016006c00e8021116e1d141a38083011e007400d8021116e1d1401b800b0ea20fe42a8862e804300844a2801a8043002c047801d003603fc3a2877306721d441f38551140a148427f8a2500ca01ac09d8736803b006c4e18021036a0a344e181eb00a603b40e2401b811e008400d800b051a01643bb80450802007202cc08f0042006c39382890202164200dc34b051a270c1d2868d0036139416e82db0b92189c4d2817100b20b7c144800b01021c6c3928153065a0bc2040c46b0871006e14680590d1a270c00d8129031e020406181d108ca046a094c01b0d1a0e944e18289001e016414c851b0a4214a427f814502e204a432587228253003c167827d02c60ba41e4845305e628e438f81290e49051600581450826069a00dc28d00b21a341d2827d1386071c3ee81a10b420b840fb8289003605c40a7401b874a09f40b783c9003610ac1cc414f828a0804391414580160a4c515851b0c721324513863a82131364536410593ee0232076c9c3038e0472070c1571489))) (q (q (ReplayFast.packedGroup 6 0x150c44b8587025a02540ee4085812a2772040c081025607e408380c709ca058c04a809f01ce033403d81e4810304ac272810702be083c04380950acd01fe0fc815d02e60162021c3ab051d005644982d70a260054021407b82f20cc41024073800209ec51e407184f6118c44c406d87ee0fa40da406b80d600640ea406b816e00640e8405b8506258a028c47b05160cdc18d404b8c12121c303401d803a012c26e81a8809700743ab402786260cdc028401d803a1374000401d87c200743918027020a09e414e4027820a00743918027009613bc27f81a7121a104a025c01d0e4622d419180b5022e282c3a0401d803a1dcc1cf804b10921d32025c01d0ee604140138533099e150c44b836f04ba253a00ec027003a0d2c3a6805b0e46012c0c7807b0ec10076082802700d61d840368195003a1d0414f87750f5204e42cc847b092e1dc41a98594803b04140358761046600743ba406d804e1d340358761031e012a035c105045e08b43ba829f0e81016e0c8804b876a04f2013c14102e2009c4588722804f009c3b9817506961d32013c10502e205f40bb87230a721d32002c1810009004e0098618803b09dc1fe83a5031e28d2009ca31135a0f22007c623058e18aa000c001001e004c1ff80130276027c00e8027006e06a40c483db020a02640c6806b0c7e012c0468230809706a40c483db0141009e09d8017031206a40bd83db020a026401384010851009e00b81c9043615aa00ec1050276004c0fa816f003a005c02d81c702d900760d4822d013222cc040817302a2012426184ff0345004e00e8013004e06a409d818b03120f6c065817d03ea01c451d8080804f06a409d818b002606241ed8017045a01ea009c013003b04ec04a809f00fd00460bc8872801f0004008801d028a0cf41588095004e099c037811910f200940a7800f018d009e0a28059019e098c1e5401d800200440138073003a0394364401d80020074008806d00e6012c0678271010a2744081816a810b0254067833d0a6213c408640738022106c00e801100da01cc067833d012a02140e8817d04d50216158833d06ca27e2039c33d025e07ec0f4406d8836075403980d90052018c53084c702ce224c04240278022027c013809500fe01ac013801d00da0f6c008809f004e025400e806d00fe06340508177014a028c09440a5803a027c008818d014218fc01b808d824a100405282270c0e00dc26f801f048202342fc82c30bf50296301814b075a087c30440a38522023a050c4010bc501fe084810304d901b604a833d0382255c26089071129012e08881e8804f027c00880df004e025c035804b0141009e06f809703aa03642db8565004e059a00ec013003a051406782b1067a0044063806d006e08e408d82d508ad01b60a2805901a60cf40638099097625fa00ec013003a0cf4008805b812a027c1d2846f031e016c34682e505c2042401b8511056e072c4e187dc80b7076c1af820f02be1762013c10301e90076008827d003a07540cc8037026e08e406f82910141007633e81c3002201cc53081c702cd004600b802700da016c02c8145036a0cf422a839f04fe00742978543002204dc0b883d507650046036805b036a005c0a2833d003a14ac26b82b10a4e0e7c22a80c70496094c08d8015002220cc081814e80b701b4013801700b60cf411680a3014a00bc36488b101ee1004027810300fe0d7c33d40a5802e025405281c1029a255a052c22d01aa0cf40bd826512b1028e0f4857f11c2007202dc1b700b614ec2a082b111262274130808502cd01b6013806d00b226640368145004e016404f8095002e22cc04881bb0392083c0af85d480db004c036801701aa0254149809f045a0cf40c883b9002e270c0f580a305ca0d7c2e785f30bc21554056823d08be17c410386008147064407b864504dd01b601381d51332005c03681731166020a036c0df02ae19f40e188b3023a06440af816706be0c9430d4027802e0834013806d028a06d419e84550c6a0a22036c017014601b419e820480db06dc158818507b6029202dc57f036d009e0138145067a16dc4ef814f05aa040c08d4027802e083402d80f9002605e403084cd120e076406f833d021d0006000802700da16b40c5406d828204140d4809700da06242a782c5099501b60ed80fb010200640ba8126804f000401380b100da16b402c40b1828216b40f2406d8b5a03ec04b81d10097050c23c84c112ad009e013814100960704063817d00d9012e02580fb0519012e07d80c10a9e132c26b80b100720ac406c804a8183008c0d840b1816202440da818314c225c40a784cb09ae050c07e811a816303ec0d9812f02520f6c0a888a4804f000401381db08b201640a081e500f2054422c80fb02b20742013c00103b600040138287015203641588197008e050c26b852b119e071c0a740a981f6046a013c141004e023c0ba806d92e229842638893022a091a013c1b301f604a40ba80d9024d00060588001004e06240368945031501b60d4801702f60504082805b0432049a025c01b0449010e06280a8804f009c0a08043128a0162021c017008611542bf8541113a012c07d82b101b6090a025c0170afe14fc26b80fb028625140e84043928a07a2013c017004e0a1c07581b4804f005c06e81410146009c02581c0804f) (ReplayFast.packedGroup 6 0xa00ec00505020d6402683dd045e01640dd86710cda19cc33a805702420b2400e405987ba01dc4ae843d023e1a0202bc66d041219da02ac0550009013e00b800503be013c1bc8423114e0d6402ac08307c2054c0e9404f80960a044714029850a09344c5804b050200a44718313009e090412289fa809f0c641408307138201c416e8377039a110420a404b809e118c14280051316005c025823d020200a4126804782d600840bc8046805300a400b404b850a262c231804a80a313940b3404b802e28dc028802980520714044804a80a3001411783dd087a1a02026c04d131600a40e281790095013e17d868c80970714023c0d70049010e06b80c8804f002c0838027007f00fc04f4041807e058201dc03f02bd000e12f8002806700cc0014015835e005201ac313079900c60c98004803b114c00e402f81c20012012c1270009008e021800480430404105400782ae00161428005028a02a41428001050a00140a28007036a008c45b8059017e0a1c0a08097004a0a1403184cb118219a402482af0041008e1428007036a065c0238171002b0a141d288d503ce2692003c285000a051445b80590756001c31a8183012200e413d8285000a0514080814f0802014c055847b06f604cc3244007850a00140a28101037a053a002c28500020a14005803f020e027c142800b007e001c02c80cb01261594002814f04f600542be833108f615d42768053060200864c8820e800f0a144c581b5000a053c13d800b012600fc083809f00a610042428222800b09ec142800b012600fc08385c305b2040c08d8007131606d401181cb06d2027c20080f107aa005c2fc8135000a0d3c04885ff058200842fd4023850a011c0cb84b8800f0a1400580590206046c0d081a511a6131c44980b90132008c02e84cd120e04341a4810b0996135c0378889122e08a405381d7000e21a2016c3d300da0022015c5cb08c60c2a013c0990add0076244804a8037095412b8041067500160aa8371017613dc0024015828e120a009c2b5037100360ab8566800f00ec11a40038006001c17e89f480070004001827b0056079406381c102fa002c00d800d0086058c003839f00260c2409180bf0946131c1088453149a005400b40138026048c00180010016006c1ac840303820e7c01581e5018e05f4006804302c6038c05f81170ab5004e00580fb0035001e0098007001a000c00e81f703fa07040b18043056a0acc13d802d0012121423d832f0266009c34d402d8006100200ec013001a0acc12e884704a9004e1428000800f0abc00680030eb21d6c1cf828b00260074015857100561c7402b800d0eb209a400382588027031c00985f70035004e063827500561c740068759020e0254065809f00260d5418081330ba60132009c107013e00ac38e80cb012a00343ac833105660ad402386b30b9e0bfc0a4400f87e227ca001c003050a0d2c0474003850a00ac0f2800b00360ebc005801b0006005c00081fd03ee063c080820b08da03bc140805f07220c3c0148481084a00d2001c285000604040008281005e05fc0fc812b005a00c41ac846302be083c06b81bb074a004c04e860d0c4a18b40b2868d0c3e0bfc0ff800f12de1882018c02d050a1012016c28500020a04095802d00520f7421e83a5087e057c1078652805b0a1400081f9025606ec1d28995005a057c10789ad07c218a2017c02b050a0792016c285018d0036080801b02060032015c02d00560a0c45b80bd00360a6c005402d805622dc00d825d001500ae4c581ab000100a60a080ec801b002c139810704ba0c74006402785f2052200dc28501bd000e00180de8017002c01780008017031c01480ed0016070400d81e502fa009c03084cd120e24da014c107004e027c04a8003002e000423380c70016070400d81e502fa09ec2b2806101d2131c26581231126135c0148201027e0b641a78552804f006c06581e4803700040018069002d002e0008003002e08ec00082810006005c236800b0226048c06381e509ca058c00d84fd011d006e00181db002d002e00180170002189c21781f703fa103c00040038016000413d8003011e07dc0fe80c70036264410183a103ca170c068807b02c5006e0058107013e025406381ed0381002e0018073000200ac4f68a33003600b4005802701a2270c10283490972014a013c1e907da015408384010972014c0b5848506c6009a017c27b067d00b61a5802a80372634519805901a200c403982af036a00a404a81850996135c00d807c80570244039802b00f2034403b8065097201ec061402b9426141c4cc81290186014402940038002041c04080730006016c0178283060a019c027850703f204ac03984d1020e08ac0578169003d000e03f800300b2021c23c84cd0b89000e09581f90056066c272807300fe0abc06681bb005a0254001847909ae13342758063013605aa015c1f9025601cc268807f00560212043c073055e021a015c02b01a20abc03184cb09ae021e04a8434810b01fc0fc810700b206ec0e7822d03c61962040c0c7010207041ed8107010e00dc063822d03ee07f409581f90ebe025404f81f3024606ec04285e50bd6134c11e84ab094e224c2f485ed04020b1c25c85e6810f041c04080c7045a07040c0812b03f207940cd80d10056018c2c984cf12b6)) (q (ReplayFast.packedGroup 4 0x14040d681510076159a003c0090006003404b803f02e2001c2b2806b020600440028049097a130c26484ff0026032c0f4800f00a5004e0028003002207542a781b6800f001c001400d8012004c001803f000a025c01d800c802700dc4f44009801200e44e188df002a004c004803904f6040412788a904b61d9c4794015801200e446f89c312da09ec00a824f06ea16c200ac009056600e4092801f01f6022c03a400980120a1445b8003000a00f403c810102ee008c0184009802222dc1428003000a07a40df815102ea010c00b8009080a02cc00c802480130a140808003002200b40174003806600441428401000604040088285005a0024242837b090a008401a831f0089002e008840080070a140058033000609ec0e1867d049212e44fd401180220a04001801a8023270c00883d3006205c400a4011842600740838285001613940148027013200fc2bb8011095215e41ca8567005707840204011820e002c01f8099000a262c00b802b0aea0abc198816b019619ac0084027803a0a140028017045a009a014c01d020e0a140028017045a08f4013401d850a0074002898b002e00a408080468053014400ec285003a0a04025858511c50076025828111c600a402780170626012c1bc824106ee0dcc4d6804d13860072026c0550076) (ReplayFast.packedGroup 2 0x1428001050a000c0048097007e001c2b480050006002c2bb819d033e159c015856e800f00240088005000600fc04b800d000e003c0c380f3020600b42008576801f000c008819b03f2088410b8215043a15ec2b7856d0ad6107c0eb81ef0a12)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16252 : (runProg 6 (evenMask 217) (s16252,get4 s16252 0) p16252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h52 h55 h71 h72 h74 h85 h98 h99 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u101 (R u99 (R u71 Z1997 71) 99) 101)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u79 := (R (R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72) u103 103)
  have u87 := (R (R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72) u103 103)
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u87 (R u85 (R u71 Z1177 71) 85) 87)
  have u83 := (R u87 (R u85 (R u71 Z1186 71) 85) 87)
  have u95 := (R u87 (R u85 (R u71 Z1188 71) 85) 87)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s16252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7428 u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1505,(R (R (R Z2908 u88 88) u116 116) u119 119),Z5040⟩,⟨⟨(R u10 Z483 10),Z7809,(R u10 Z483 10),(R u10 Z483 10)⟩,(R u101 Z1939 101),(R (R Z3262 u95 95) u119 119),Z5747⟩,⟨(R u79 (R u71 Z759 71) 79),Z2368,Z3566,Z6504⟩,⟨Z1113,(R (R (R Z2642 u83 83) u116 116) u119 119),(R (R Z4757 u8 8) u72 72),Z6924⟩⟩,⟨⟨⟨Z35,Z7480,Z35,Z35⟩,Z1546,(R u121 Z2973 121),Z5341⟩,⟨(R (R Z614 u74 74) u108 108),(R u121 Z2093 121),Z3284,Z5854⟩,⟨Z822,(R u79 Z2421 79),Z3694,Z6723⟩,⟨Z1219,(R u101 Z2732 101),(R (R Z4831 u8 8) u72 72),Z6984⟩⟩,⟨⟨⟨Z149,Z7543,Z149,Z149⟩,(R u98 Z1752 98),(R (R Z3102 u108 108) u116 116),Z5386⟩,⟨(R u10 Z677 10),(R u44 Z2224 44),Z3355,Z6058⟩,⟨Z925,Z2450,Z3814,Z6787⟩,⟨(R Z1354 u74 74),Z2800,(R (R Z4888 u8 8) u72 72),Z7296⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z7679 u88 88),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u98 Z1857 98),Z3196,Z5460⟩,⟨Z700,(R u101 Z2313 101),Z3443,Z6358⟩,⟨(R (R (R Z1040 u83 83) u88 88) u116 116),Z2485,Z4657,Z6833⟩,⟨(R u91 Z1425 91),(R u55 (R u52 Z2866 52) 55),Z4959,Z7350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z7436,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1511,(R u121 Z2931 121),Z5052⟩,⟨⟨(R u91 Z548 91),Z7836,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u55 (R u37 Z1961 37) 55),Z3266,(R Z5775 u36 36)⟩,⟨Z789,Z2377,Z3593,Z6530⟩,⟨(R u85 Z1127 85),(R u52 Z2652 52),(R (R Z4786 u8 8) u72 72),Z6940⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z7504 u88 88),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u27 Z1554 27),(R u121 Z2977 121),Z5348⟩,⟨(R Z640 u15 15),(R u121 Z2106 121),Z3309,Z5954⟩,⟨(R u85 (R u65 Z875 65) 85),Z2438,Z3743,Z6730⟩,⟨(R (R Z1225 u8 8) u23 23),(R u101 (R u85 Z2746 85) 101),(R (R Z4838 u8 8) u72 72),Z6991⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z7635 u88 88),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u98 (R Z1760 u97 97) 98),(R u121 Z3138 121),Z5405⟩,⟨Z681,(R u44 Z2239 44),Z3373,Z6234⟩,⟨Z933,(R u44 Z2454 44),Z3854,Z6795⟩,⟨(R Z1358 u74 74),Z2804,Z4905,Z7304⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z7707,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R (R u37 Z1888 37) u38 38),Z3201,Z5587⟩,⟨Z707,(R u101 Z2322 101),Z3470,(R Z6450 u88 88)⟩,⟨(R u85 Z1073 85),(R u121 Z2519 121),(R (R Z4736 u8 8) u72 72),Z6857⟩,⟨(R u91 Z1429 91),(R u52 Z2870 52),Z4984,Z7385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z7443,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1519,(R u121 Z2938 121),Z5084⟩,⟨Z565,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3271,(R Z5783 u36 36)⟩,⟨(R Z803 u8 8),Z2381,Z3620,Z6618⟩,⟨(R u85 Z1131 85),(R u52 Z2660 52),(R (R Z4800 u8 8) u72 72),Z6953⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7511 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1622,(R u121 Z2981 121),Z5357⟩,⟨(R u79 Z660 79),(R u44 (R u10 Z2130 10) 44),Z3314,(R Z5982 u88 88)⟩,⟨Z904,(R u44 Z2442 44),Z3749,Z6771⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z2776 u38 38),(R (R Z4855 u8 8) u72 72),Z7015⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z7642 u88 88),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,(R u99 Z1799 99),(R u121 Z3150 121),Z5410⟩,⟨Z685,(R u37 Z2278 37),Z3380,Z6306⟩,⟨Z1001,Z2465,Z3879,Z6803⟩,⟨(R u91 Z1382 91),(R u55 (R Z2830 u23 23) 55),Z4917,(R Z7332 u88 88)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z7720,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3206,Z5621⟩,⟨Z717,(R Z2351 u38 38),Z3475,(R Z6463 u88 88)⟩,⟨Z1095,(R u52 Z2554 52),(R (R (R Z4741 u8 8) u36 36) u72 72),Z6869⟩,⟨Z1470,Z2874,Z4995,Z7400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7467,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1541,(R u121 Z2943 121),Z5314⟩,⟨(R u44 Z583 44),(R (R (R Z2037 u8 8) u36 36) u38 38),Z3279,Z5848⟩,⟨(R u79 Z810 79),(R Z2404 u15 15),Z3689,Z6716⟩,⟨Z1141,(R u52 (R Z2670 u36 36) 52),(R (R Z4812 u8 8) u72 72),(R Z6976 u88 88)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z7519,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R (R Z1653 u88 88) u95 95),(R u121 (R u91 Z3040 91) 121),(R Z5376 u36 36)⟩,⟨Z673,Z2170,Z3339,Z6018⟩,⟨Z910,(R u44 Z2446 44),Z3799,Z6779⟩,⟨Z1307,Z2784,(R (R Z4879 u8 8) u72 72),Z7030⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7666 u88 88),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u99 (R (R Z1815 u67 67) u97 97) 99),Z3181,Z5432⟩,⟨(R u10 Z689 10),(R u101 Z2304 101),Z3417,Z6326⟩,⟨Z1029,Z2477,Z4107,(R Z6824 u88 88)⟩,⟨(R u91 Z1421 91),(R u55 Z2862 55),Z4945,(R Z7340 u88 88)⟩⟩,⟨⟨⟨(R u10 Z475 10),Z7731,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u101 Z1935 101),Z3210,Z5661⟩,⟨(R Z723 u74 74),Z2356,Z3495,(R Z6476 u88 88)⟩,⟨Z1109,(R u98 Z2586 98),(R (R Z4748 u8 8) u72 72),Z6882⟩,⟨Z1500,(R u52 Z2878 52),Z5025,Z7408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7429 u88 88),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1506,(R (R Z2909 u88 88) u119 119),Z5043⟩,⟨⟨(R u10 Z484 10),Z7811,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u101 Z1940 101),(R (R Z3263 u95 95) u119 119),Z5749⟩,⟨(R u79 (R u71 Z765 71) 79),Z2371,Z3570,Z6514⟩,⟨Z1114,(R u52 Z2648 52),(R (R Z4759 u8 8) u72 72),Z6926⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7482,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1548,(R u121 Z2974 121),Z5343⟩,⟨(R (R Z617 u74 74) u108 108),(R u121 Z2096 121),Z3300,Z5857⟩,⟨(R Z829 u72 72),Z2435,Z3696,Z6725⟩,⟨(R (R Z1222 u8 8) u23 23),(R u101 Z2734 101),(R (R Z4832 u8 8) u72 72),Z6986⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7554,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u98 Z1754 98),(R (R Z3103 u108 108) u116 116),Z5399⟩,⟨(R u10 Z678 10),(R u44 Z2226 44),Z3357,Z6070⟩,⟨Z930,Z2451,Z3816,Z6788⟩,⟨Z1355,Z2801,(R (R Z4890 u8 8) u72 72),Z7299⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z7681 u88 88),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u37 Z1879 37),Z3198,Z5462⟩,⟨Z701,(R u101 Z2316 101),Z3446,Z6370⟩,⟨(R u87 (R u85 Z1069 85) 87),(R Z2486 u108 108),Z4659,Z6834⟩,⟨(R u91 Z1426 91),(R u55 Z2867 55),Z4962,Z7371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z7438,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1513,(R u121 Z2932 121),Z5053⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z7847,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R u55 (R u37 Z1972 37) 55),Z3268,(R Z5776 u36 36)⟩,⟨(R (R Z798 u8 8) u15 15),Z2378,Z3613,Z6532⟩,⟨(R u85 Z1128 85),(R u52 Z2654 52),(R (R (R Z4789 u8 8) u36 36) u72 72),Z6941⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7506 u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1606,(R u121 Z2978 121),Z5349⟩,⟨Z643,(R u121 Z2109 121),Z3310,Z5966⟩,⟨Z883,Z2439,Z3745,Z6764⟩,⟨(R Z1227 u8 8),Z2753,(R (R Z4842 u8 8) u72 72),Z7010⟩⟩,⟨⟨⟨Z181,(R Z7637 u88 88),Z181,Z181⟩,(R u98 (R Z1761 u97 97) 98),(R u121 Z3142 121),Z5406⟩,⟨(R u10 Z682 10),(R u44 (R Z2248 u36 36) 44),Z3375,(R Z6246 u88 88)⟩,⟨Z934,Z2455,Z3861,Z6798⟩,⟨(R u27 Z1377 27),Z2805,Z4908,(R Z7308 u88 88)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7709,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u101 Z1891 101),Z3203,Z5596⟩,⟨Z711,Z2325,Z3471,(R Z6452 u88 88)⟩,⟨(R u87 (R u85 Z1081 85) 87),(R u121 Z2525 121),(R (R Z4738 u8 8) u72 72),Z6858⟩,⟨(R u91 Z1430 91),(R u52 Z2871 52),Z4987,Z7389⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7462,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1533,(R u121 Z2939 121),Z5098⟩,⟨(R u10 Z576 10),(R (R (R Z2034 u8 8) u36 36) u38 38),Z3272,Z5798⟩,⟨(R u79 Z804 79),Z2382,Z3661,Z6626⟩,⟨Z1138,(R u52 Z2662 52),(R (R Z4802 u8 8) u72 72),Z6954⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z7514,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1626,(R u121 Z2982 121),Z5361⟩,⟨(R Z669 u69 69),(R u98 Z2148 98),Z3315,(R Z5984 u88 88)⟩,⟨Z905,Z2443,Z3750,Z6773⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z2777 u38 38),(R (R Z4857 u8 8) u72 72),Z7022⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),(R Z7661 u88 88),(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,(R (R u99 (R Z1812 u97 97) 99) u103 103),Z3158,Z5412⟩,⟨Z686,(R u37 Z2284 37),Z3412,Z6308⟩,⟨(R u52 Z1002 52),Z2470,Z3881,(R Z6818 u88 88)⟩,⟨(R u91 Z1385 91),Z2859,Z4920,(R Z7335 u88 88)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7722,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u101 (R u98 Z1932 98) 101),Z3207,Z5647⟩,⟨(R Z718 u74 74),(R Z2353 u38 38),Z3489,(R Z6464 u88 88)⟩,⟨Z1106,(R u98 Z2573 98),(R (R Z4742 u8 8) u72 72),Z6871⟩,⟨(R u85 Z1481 85),Z2875,Z5005,Z7403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7474,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1542,(R u121 Z2944 121),Z5320⟩,⟨Z608,(R (R Z2059 u72 72) u103 103),Z3281,Z5849⟩,⟨(R u79 Z813 79),(R Z2406 u15 15),Z3690,Z6717⟩,⟨(R Z1147 u88 88),(R u52 (R Z2673 u36 36) 52),(R (R Z4826 u8 8) u72 72),(R Z6977 u88 88)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7521,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1654 u88 88) u95 95),(R u121 (R u91 Z3041 91) 121),(R Z5377 u36 36)⟩,⟨Z674,(R u99 Z2207 99),Z3341,Z6042⟩,⟨Z913,(R u44 Z2447 44),Z3810,(R Z6781 u88 88)⟩,⟨(R u10 Z1324 10),Z2786,(R (R Z4883 u8 8) u72 72),Z7035⟩⟩,⟨⟨⟨Z247,(R Z7673 u88 88),Z247,Z247⟩,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),Z3193,Z5441⟩,⟨(R u10 Z690 10),(R u101 Z2307 101),Z3418,Z6338⟩,⟨(R (R Z1036 u83 83) u88 88),Z2481,Z4175,(R Z6826 u88 88)⟩,⟨(R u91 Z1422 91),(R u55 Z2863 55),Z4946,(R Z7342 u88 88)⟩⟩,⟨⟨⟨(R u10 Z480 10),Z7803,(R u10 Z480 10),(R u10 Z480 10)⟩,(R u101 (R u98 Z1936 98) 101),(R u55 Z3219 55),Z5734⟩,⟨(R u79 (R u71 Z752 71) 79),Z2358,Z3546,(R Z6482 u88 88)⟩,⟨Z1110,(R u98 Z2587 98),(R (R Z4749 u8 8) u72 72),Z6917⟩,⟨Z1501,Z2879,Z5032,Z7410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7431 u88 88),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1507,(R (R (R Z2910 u88 88) u116 116) u119 119),Z5047⟩,⟨⟨(R u10 Z485 10),Z7816,(R u10 Z485 10),(R u10 Z485 10)⟩,(R u101 Z1941 101),Z3264,Z5751⟩,⟨(R (R u79 Z773 79) u95 95),Z2374,Z3572,Z6522⟩,⟨Z1115,(R u52 Z2649 52),(R (R Z4761 u8 8) u72 72),(R Z6934 u88 88)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z7487,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1549,(R u121 Z2975 121),Z5345⟩,⟨Z618,(R u121 Z2100 121),Z3303,Z5863⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 Z2436 44),Z3727,Z6726⟩,⟨(R Z1223 u23 23),(R u101 (R u85 Z2736 85) 101),(R (R Z4835 u8 8) u72 72),Z6987⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z7558,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u98 Z1758 98),(R u57 Z3112 57),Z5403⟩,⟨Z679,(R u44 Z2233 44),Z3359,Z6072⟩,⟨Z931,(R u44 Z2452 44),Z3823,Z6790⟩,⟨(R Z1356 u74 74),Z2802,(R (R Z4894 u8 8) u72 72),Z7301⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z7686 u88 88),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R u37 Z1880 37),Z3199,(R Z5469 u36 36)⟩,⟨Z705,(R u101 Z2317 101),Z3447,Z6372⟩,⟨(R u87 (R u85 Z1070 85) 87),(R Z2487 u108 108),(R (R Z4733 u8 8) u72 72),Z6836⟩,⟨(R u91 Z1427 91),(R u55 Z2868 55),Z4980,Z7372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z7439,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1515,(R u121 Z2933 121),Z5075⟩,⟨(R u91 Z554 91),Z2011,Z3269,(R Z5779 u36 36)⟩,⟨(R (R Z799 u8 8) u15 15),Z2379,Z3614,Z6606⟩,⟨(R u85 Z1129 85),(R u52 Z2656 52),(R (R Z4792 u8 8) u72 72),(R Z6947 u88 88)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z7507 u88 88),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1620,(R u121 Z2979 121),Z5350⟩,⟨Z654,(R Z2112 u97 97),Z3311,Z5968⟩,⟨Z898,(R u44 Z2440 44),Z3746,(R Z6767 u88 88)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2771,(R (R Z4847 u8 8) u72 72),Z7011⟩⟩,⟨⟨⟨Z187,(R Z7638 u88 88),Z187,Z187⟩,(R u98 (R Z1762 u97 97) 98),(R u121 Z3143 121),Z5408⟩,⟨(R u10 Z683 10),(R u44 (R Z2249 u36 36) 44),Z3376,Z6296⟩,⟨Z935,Z2463,Z3866,Z6800⟩,⟨(R u91 Z1378 91),(R u55 Z2827 55),Z4910,Z7312⟩⟩,⟨⟨⟨Z406,Z7711,Z406,Z406⟩,(R u101 Z1892 101),Z3204,Z5604⟩,⟨Z712,Z2329,Z3472,(R Z6461 u88 88)⟩,⟨(R u87 (R u85 Z1083 85) 87),(R u121 Z2529 121),(R (R Z4739 u8 8) u72 72),Z6860⟩,⟨(R Z1468 u21 21),(R u52 Z2872 52),Z4988,Z7396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7463,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1534,(R u121 Z2941 121),(R Z5153 u36 36)⟩,⟨(R u44 (R u10 Z578 10) 44),(R (R Z2035 u8 8) u38 38),Z3273,Z5819⟩,⟨(R u79 Z806 79),Z2394,Z3663,Z6680⟩,⟨Z1139,(R u52 Z2665 52),(R (R Z4806 u8 8) u72 72),(R Z6971 u88 88)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7516,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1628,(R u121 (R u91 Z3029 91) 121),Z5367⟩,⟨Z671,(R u98 Z2160 98),Z3316,Z5998⟩,⟨Z906,Z2444,Z3752,Z6774⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z2778 u38 38),(R (R (R Z4861 u8 8) u36 36) u72 72),Z7024⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z7662 u88 88),(R Z191 u67 67),(R Z191 u67 67)⟩,(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),Z3178,Z5415⟩,⟨Z687,(R u37 Z2285 37),Z3413,Z6318⟩,⟨(R u52 Z1005 52),Z2475,(R (R Z4007 u8 8) u72 72),(R Z6821 u88 88)⟩,⟨(R (R u91 (R Z1393 u83 83) 91) u95 95),(R u55 (R u52 Z2860 52) 55),Z4939,(R Z7337 u88 88)⟩⟩,⟨⟨⟨(R Z455 u74 74),Z7724,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u101 Z1933 101),Z3208,Z5648⟩,⟨(R Z719 u74 74),(R Z2354 u38 38),Z3491,(R Z6470 u88 88)⟩,⟨Z1107,(R u98 Z2577 98),(R (R Z4744 u8 8) u72 72),Z6873⟩,⟨(R u85 Z1482 85),(R u52 Z2876 52),Z5008,Z7405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7476,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1543,(R u121 Z2945 121),Z5323⟩,⟨(R Z612 u74 74),(R (R Z2060 u72 72) u103 103),Z3282,Z5851⟩,⟨Z815,(R u79 Z2415 79),Z3691,(R Z6719 u88 88)⟩,⟨Z1214,Z2700,(R (R Z4827 u8 8) u72 72),(R Z6979 u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7540,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1656 u88 88) u95 95),(R u52 (R u44 Z3069 44) 52),(R Z5378 u36 36)⟩,⟨Z675,(R u99 Z2214 99),Z3352,Z6046⟩,⟨Z921,(R u44 Z2448 44),Z3811,Z6782⟩,⟨Z1329,Z2792,(R (R Z4885 u8 8) u72 72),Z7293⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z7675 u88 88),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u99 (R u98 Z1845 98) 99),Z3194,Z5443⟩,⟨Z691,(R u101 Z2310 101),Z3420,Z6340⟩,⟨(R (R (R Z1037 u83 83) u88 88) u116 116),(R Z2482 u108 108),Z4297,(R Z6828 u88 88)⟩,⟨(R u91 Z1423 91),(R u55 (R u52 Z2864 52) 55),Z4948,Z7345⟩⟩,⟨⟨⟨(R u10 Z481 10),Z7805,(R u10 Z481 10),(R u10 Z481 10)⟩,(R u101 (R u98 Z1937 98) 101),(R Z3258 u119 119),Z5735⟩,⟨(R u79 Z754 79),Z2361,Z3547,(R Z6490 u88 88)⟩,⟨Z1111,(R Z2589 u116 116),(R (R Z4750 u8 8) u72 72),(R Z6920 u88 88)⟩,⟨Z1502,Z2899,Z5037,(R Z7423 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7433 u88 88),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1509,(R (R Z2911 u88 88) u116 116),Z5051⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z7834,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,(R u37 Z1960 37),Z3265,(R Z5770 u36 36)⟩,⟨Z777,Z2376,Z3589,Z6524⟩,⟨(R u85 Z1126 85),(R u52 Z2651 52),(R (R Z4784 u8 8) u72 72),Z6938⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7501 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1550,(R u121 Z2976 121),Z5346⟩,⟨(R Z639 u15 15),(R u121 Z2102 121),Z3308,Z5870⟩,⟨(R u65 Z866 65),Z2437,Z3742,Z6728⟩,⟨(R (R Z1224 u8 8) u23 23),(R u101 (R u85 Z2745 85) 101),(R (R Z4836 u8 8) u72 72),Z6989⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z7565,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u98 (R Z1759 u97 97) 98),(R u121 Z3136 121),Z5404⟩,⟨Z680,(R u44 Z2235 44),Z3372,Z6090⟩,⟨Z932,(R u44 Z2453 44),Z3824,(R Z6794 u88 88)⟩,⟨(R Z1357 u74 74),Z2803,(R (R Z4898 u8 8) u72 72),Z7302⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z7706,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u37 Z1885 37),Z3200,Z5504⟩,⟨Z706,(R u101 Z2320 101),Z3469,Z6390⟩,⟨(R u87 (R u85 Z1072 85) 87),(R u121 Z2516 121),(R (R Z4735 u8 8) u72 72),Z6838⟩,⟨(R u91 Z1428 91),(R u55 Z2869 55),Z4982,Z7374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z7441,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1518,(R u121 Z2934 121),Z5081⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R Z2032 u36 36) u38 38),Z3270,(R Z5780 u36 36)⟩,⟨(R (R Z801 u8 8) u15 15),Z2380,Z3619,Z6608⟩,⟨(R u85 Z1130 85),(R u52 Z2658 52),(R (R Z4795 u8 8) u72 72),Z6951⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7509 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1621,(R u121 Z2980 121),Z5352⟩,⟨(R u79 Z656 79),Z2117,Z3313,Z5974⟩,⟨Z901,(R u44 Z2441 44),Z3747,Z6768⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z2774 u38 38),(R (R Z4852 u8 8) u72 72),Z7013⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z7640 u88 88),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,(R u98 (R Z1763 u97 97) 98),(R u121 Z3144 121),Z5409⟩,⟨(R u10 Z684 10),Z2276,Z3378,(R Z6302 u88 88)⟩,⟨Z989,Z2464,Z3868,Z6801⟩,⟨(R u91 Z1381 91),(R u55 (R Z2829 u23 23) 55),Z4914,Z7314⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z7718,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u101 Z1901 101),Z3205,Z5606⟩,⟨Z713,(R Z2350 u38 38),Z3473,(R Z6462 u88 88)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z2541,(R (R Z4740 u8 8) u72 72),Z6862⟩,⟨(R Z1469 u21 21),Z2873,Z4991,(R Z7399 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7465,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1540,(R u121 Z2942 121),Z5191⟩,⟨(R u44 (R u10 Z580 10) 44),(R (R Z2036 u8 8) u36 36),Z3274,Z5847⟩,⟨(R u79 Z807 79),Z2403,Z3666,Z6715⟩,⟨Z1140,(R u52 (R Z2668 u36 36) 52),(R (R Z4809 u8 8) u72 72),(R Z6974 u88 88)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z7517,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1648,(R u121 (R u91 Z3038 91) 121),Z5371⟩,⟨(R u10 Z672 10),(R (R Z2166 u74 74) u108 108),Z3326,Z6000⟩,⟨Z909,Z2445,Z3756,Z6776⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z2779 u38 38),(R (R (R Z4864 u8 8) u36 36) u72 72),Z7028⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7664 u88 88),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),Z3180,Z5431⟩,⟨(R u10 Z688 10),(R u37 Z2291 37),Z3415,Z6320⟩,⟨(R u52 Z1008 52),Z2476,Z4105,(R Z6823 u88 88)⟩,⟨(R u27 Z1395 27),(R u55 Z2861 55),(R Z4942 u36 36),(R Z7338 u88 88)⟩⟩,⟨⟨⟨(R u10 Z472 10),Z7726,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u101 Z1934 101),Z3209,Z5649⟩,⟨(R Z720 u74 74),(R Z2355 u38 38),Z3493,(R Z6474 u88 88)⟩,⟨Z1108,(R u98 Z2584 98),(R (R Z4747 u8 8) u72 72),Z6875⟩,⟨(R Z1496 u95 95),(R u52 Z2877 52),Z5010,Z7406⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z7478,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1545,(R u57 Z2953 57),Z5340⟩,⟨(R (R Z613 u74 74) u108 108),(R (R Z2061 u72 72) u103 103),Z3283,Z5853⟩,⟨Z819,(R u79 Z2418 79),Z3692,Z6720⟩,⟨Z1216,(R u55 (R u37 Z2703 37) 55),(R (R Z4829 u8 8) u72 72),(R Z6981 u88 88)⟩⟩,⟨⟨⟨Z141,Z7541,Z141,Z141⟩,(R (R Z1657 u88 88) u95 95),(R (R Z3099 u108 108) u116 116),(R Z5379 u36 36)⟩,⟨(R u10 Z676 10),(R Z2219 u108 108),Z3353,(R Z6054 u88 88)⟩,⟨Z922,Z2449,Z3813,Z6785⟩,⟨Z1344,Z2794,(R (R Z4887 u8 8) u72 72),(R Z7295 u88 88)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z7677 u88 88),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u99 (R u98 Z1848 98) 99),Z3195,Z5452⟩,⟨Z699,(R u101 Z2311 101),Z3441,(R Z6354 u88 88)⟩,⟨(R (R (R Z1038 u83 83) u88 88) u116 116),(R Z2483 u108 108),Z4299,Z6831⟩,⟨(R u91 Z1424 91),(R u55 (R u52 Z2865 52) 55),Z4953,Z7347⟩⟩,⟨⟨⟨(R u10 Z482 10),Z7807,(R u10 Z482 10),(R u10 Z482 10)⟩,(R u101 (R u98 Z1938 98) 101),(R (R Z3259 u95 95) u119 119),Z5737⟩,⟨(R u79 (R u71 Z755 71) 79),Z2362,Z3550,Z6502⟩,⟨Z1112,Z2594,(R (R Z4755 u8 8) u72 72),Z6921⟩,⟨Z1504,(R (R (R Z2907 u88 88) u116 116) u119 119),Z5038,(R Z7426 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16252 ok16252)
