import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s30535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224686273) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608580) (lf 783720902490964012) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125908377182341) (lf 9298023806540972556346) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 129751768203276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 147337511018500) (lf 3309867) (lf 147337511018500) (lf 147337511018500)) (node (lf 103915460010125) (lf 1080969473014235200) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731087) (lf 10738393120) (lf 7449731087) (lf 7449731087)) (node (lf 110620845065368920025317422) (lf 7305793440084505690132) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14429642899) (lf 3514795) (lf 14429642899) (lf 14429642899)) (node (lf 516135) (lf 8855193843688383250456) (lf 516135) (lf 516135)) (node (lf 14967087323) (lf 1062926485121237000) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 120957017227296) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165839) (lf 94568469520428) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187741) (lf 1117015863360159840) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051105) (lf 107759119400968) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105067180221) (lf 13154189380) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 6912548903) (lf 1116987274916986924) (lf 6912548903) (lf 6912548903)) (node (lf 7047094343) (lf 9150666050922397696102) (lf 7047094343) (lf 7047094343)) (node (lf 1925227) (lf 87970459942926) (lf 1925227) (lf 1925227))) (node (node (lf 13892837519) (lf 3440955) (lf 13892837519) (lf 13892837519)) (node (lf 11745468585) (lf 1035951072684589152) (lf 11745468585) (lf 11745468585)) (node (lf 5839167571) (lf 16577495108) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202601) (lf 129752305074196) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 101165338640532) (lf 3473779) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653869361316282518) (lf 8412724187497681911832) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1567305453124927572) (lf 9932275720) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 991351) (lf 7305793448880598712356) (lf 991351) (lf 991351))) (node (node (lf 122608365592731) (lf 125357413072996) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697948) (lf 8855211866882985787432) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474209) (lf 851976) (lf 141302345474209) (lf 141302345474209)) (node (lf 9335178535360133824700) (lf 122059079008326) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3326223) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378424328) (lf 1144009972192886830) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679555) (lf 2023432) (lf 1679555) (lf 1679555)) (node (lf 68727060930661) (lf 8707745986390446866446) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161191059) (lf 3293509) (lf 14161191059) (lf 14161191059)) (node (lf 1581225) (lf 1080990367493259366) (lf 1581225) (lf 1581225)) (node (lf 12544308438262509764628) (lf 114361222627408) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16175177937) (lf 7674737332057157451802) (lf 16175177937) (lf 16175177937))) (node (node (lf 8043618172539944263818) (lf 3383707) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416524441) (lf 837764099160358956) (lf 12416524441) (lf 12416524441)) (node (lf 139103053652125) (lf 738678302235164680) (lf 139103053652125) (lf 139103053652125)) (node (lf 136905708437688) (lf 130852890460196) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1297089473536073758) (lf 837756401438113822) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12819325087) (lf 7084333445201925619756) (lf 12819325087) (lf 12819325087)) (node (lf 55531981545509) (lf 7674512144379207122956) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445881518900173848766) (lf 990906274210873424) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764803079) (lf 3326235) (lf 4764803079) (lf 4764803079)) (node (lf 4094009381) (lf 1080966174479351866) (lf 4094009381) (lf 4094009381)) (node (lf 15906513101) (lf 1153019920293822476) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007368016167116) (lf 1071934784022577166) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136348821) (lf 3539285) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 1144052856904466556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419007622332438) (lf 15973376110) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 90170691190816) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 864774700667502616) (lf 121508719763613) (lf 121508719763613)) (node (lf 1548349) (lf 1080966175620202554) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 90166933094408) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 140750105870396) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 303139) (lf 864783496760524840) (lf 303139) (lf 303139)) (node (lf 141300197728417) (lf 9371954890327439704108) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099004218327990436) (lf 7674728317161321299980) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 70926889525345) (lf 15838576744) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 155655) (lf 9482770506747171700928) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 878304193461829676) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 8855446067257749012544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500754985) (lf 7674512145478718750734) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11611119757) (lf 3391797) (lf 11611119757) (lf 11611119757)) (node (lf 1062952877763625100) (lf 1135012668542779456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972615) (lf 1112496871106445348) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 8707745989688981749780) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619751945) (lf 3195245) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515699) (lf 6862963498122637312024) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 738668406630367240) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 130852622024736) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882915343) (lf 102265051504698) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 1117018062383415396) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313297) (lf 990900775847247880) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719037) (lf 990899677141106756) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204363) (lf 3227913) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 1144008872681259052) (lf 15503515811) (lf 15503515811)) (node (lf 5436383241) (lf 9372081032898448162936) (lf 5436383241) (lf 5436383241)) (node (lf 1007723) (lf 7231862345302922264590) (lf 1007723) (lf 1007723))) (node (node (lf 1712271) (lf 3309885) (lf 1712271) (lf 1712271)) (node (lf 12953444521) (lf 1117015862219309152) (lf 12953444521) (lf 12953444521)) (node (lf 14430134419) (lf 1112519962998456388) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 1062930883168501780) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 32437673615379) (lf 3375481) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120639541) (lf 9372026936926361485336) (lf 8120639541) (lf 8120639541)) (node (lf 123709890978005) (lf 1062930883167813640) (lf 123709890978005) (lf 123709890978005)) (node (lf 2040055) (lf 8707745998485074772004) (lf 2040055) (lf 2040055))) (node (node (lf 8191075032088930599054) (lf 131951865233475) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 9297942731852075089960) (lf 4362592315) (lf 4362592315)) (node (lf 9445746397716005126304) (lf 120953259130888) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 115457138711704186634747966) (lf 140750776959046) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 4630683653) (lf 4630683653)) (node (lf 3959808045) (lf 1008913530995081268) (lf 3959808045) (lf 3959808045)) (node (lf 1695939) (lf 135805524606984) (lf 1695939) (lf 1695939)) (node (lf 13429788193594314408036) (lf 114358739402766) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (node (lf 1080969475363537064) (lf 1144040762276560998) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 134705007206597) (lf 1071971072536854608) (lf 134705007206597) (lf 134705007206597)) (node (lf 958547) (lf 8191291202118238208026) (lf 958547) (lf 958547))) (node (node (lf 88521223397517) (lf 83572212391960) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 1080958479038808108) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 10737680392) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389615675) (lf 8117450201319434911804) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954585) (lf 1026907585788018718) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 6862999537914772619308) (lf 17114325151) (lf 17114325151)) (node (lf 59930162274341) (lf 84671790792716) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841393) (lf 1062963868517335120) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10134610055) (lf 3277089) (lf 10134610055) (lf 10134610055)) (node (lf 7315365933) (lf 1135009370007896122) (lf 7315365933) (lf 7315365933)) (node (lf 15906611405) (lf 12013649934) (lf 15906611405) (lf 15906611405)) (node (lf 9298226494919463764140) (lf 8707556838504631844884) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822230218758660702340) (lf 3178845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 810733705034629144) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 17180917879) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 8707709967489032486944) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730829) (lf 1026927927625547800) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504365) (lf 1008911880117026880) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862815) (lf 882808885621522440) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889558109) (lf 108864805060676) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 15235063971) (lf 1008898684836642856) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 9297969756748374245422) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 8707745985290935238668) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926621089857) (lf 140753327095916) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 548883) (lf 9482761497348356702400) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 963864887586111532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 9298239982621621616704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 9445399576558056931342) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 43432789794823) (lf 3522869) (lf 43432789794823) (lf 43432789794823)) (node (lf 4228243471) (lf 1026937276360065108) (lf 4228243471) (lf 4228243471)) (node (lf 14966972559) (lf 1062947929356861476) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017710) (lf 8117504222524730900500) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330428896601853558792) (lf 3211631) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2023609) (lf 8855211858086892765208) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 9529573384) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 8781650066171335786528) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357615255) (lf 107215269888064) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557073053) (lf 1135043456009207928) (lf 106115557073053) (lf 106115557073053)) (node (lf 12987084341976450596896) (lf 1153030364848504840) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139104664527069) (lf 8707863109667572662340) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1008901983371526190) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647235) (lf 103366105989128) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 7231970431693979353102) (lf 16040943843) (lf 16040943843))) (node (node (lf 1712289) (lf 3440961) (lf 1712289) (lf 1712289)) (node (lf 16174817455) (lf 1144037459983581280) (lf 16174817455) (lf 16174817455)) (node (lf 51132995624981) (lf 1112503470458011718) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419363565) (lf 90170288537626) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1270046982769172498) (lf 3473785) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 3825541145) (lf 963862689703706664) (lf 3825541145) (lf 3825541145)) (node (lf 121510733455517) (lf 882790193923571720) (lf 121510733455517) (lf 121510733455517)) (node (lf 2039929) (lf 8117504231320823922724) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140077751713934) (lf 138548935221372) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 8486529186987256873000) (lf 4228341807) (lf 4228341807)) (node (lf 6778806307) (lf 1153043558988234760) (lf 6778806307) (lf 6778806307)) (node (lf 141304358985951) (lf 8781650087062056714310) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 13221601413) (lf 13221601413)) (node (lf 3959808035) (lf 1135014320561684532) (lf 3959808035) (lf 3959808035)) (node (lf 1794243) (lf 882803942651101196) (lf 1794243) (lf 1794243)) (node (lf 13429788193594314358828) (lf 9445669792535699652622) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10182981044251920580612) (lf 3342667) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 417811) (lf 1135039060579942512) (lf 417811) (lf 417811)) (node (lf 1098999269653364932) (lf 14899634270) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 811091) (lf 122056126218266) (lf 811091) (lf 811091))) (node (node (lf 103914386186389) (lf 85772108652568) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 1135002774078980142) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 1071944679626637320) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 108864268189756) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863938201) (lf 1144001176099864606) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806208975238779568160) (lf 7084387488397454164012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 125909316706469) (lf 8707583855704349605900) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023808609) (lf 14764802140) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 954868683447631936) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376005711) (lf 9932529684) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929839) (lf 8707583860102396117012) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2080579607) (lf 3293533) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 1080949682677350424) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553853078) (lf 693631310173929480) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1728691) (lf 8707745996286051516448) (lf 1728691) (lf 1728691))) (node (node (lf 8117414157133615939724) (lf 1134990678310223896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311925) (lf 1116998271174115392) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 999902477677985800) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727329366109) (lf 8707755023276515573828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29140078370853) (lf 1035935127954047016) (lf 29140078370853) (lf 29140078370853)) (node (lf 811075) (lf 9150620984139798331438) (lf 811075) (lf 811075)) (node (lf 1108016365720846534) (lf 114358605185036) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304359002361) (lf 9445804944504986124382) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1026927928967725100) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9372081002112122585152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098345) (lf 693632414920163342) (lf 8121098345) (lf 8121098345))) (node (node (lf 1216014783430647814) (lf 3506487) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12819226767) (lf 1080981571400237142) (lf 12819226767) (lf 12819226767)) (node (lf 1513271053890756686) (lf 1112497972765573188) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 9445669795834234535956) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349909) (lf 3539313) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 9150368770466037219352) (lf 1564839) (lf 1564839)) (node (lf 68725987057755) (lf 846758097832804360) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547861) (lf 9445804910420125663264) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421577519247) (lf 123155772432480) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 6420241649148895789096) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490641) (lf 1062963868517138440) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345131228) (lf 8117504250012521594950) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3211535) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1116988374428614702) (lf 57727112224777) (lf 57727112224777)) (node (lf 876611) (lf 135803645329416) (lf 876611) (lf 876611)) (node (lf 68727060930667) (lf 7674728318260832927758) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1812111379) (lf 3178821) (lf 1812111379) (lf 1812111379)) (node (lf 16174653609) (lf 1080989267981631588) (lf 16174653609) (lf 16174653609)) (node (lf 64327672045589) (lf 13959299123) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248952559) (lf 7674728324857902694426) (lf 17248952559) (lf 17248952559))) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 1080956280015552552) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 999883785980035080) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956283577) (lf 120957285662756) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 53330676293663) (lf 756691608145297438) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 9150620980841263448104) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 1071986461069115400) (lf 15504007331) (lf 15504007331)) (node (lf 140203773386943) (lf 129756331606096) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370924) (lf 954865384912748602) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925259) (lf 9396215820) (lf 1925259) (lf 1925259)) (node (lf 139104396091621) (lf 129751902421006) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516339626131) (lf 3342673) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 1135043458626453624) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 1466472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056437) (lf 140747824168986) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730843) (lf 774702708119928856) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004373065261234) (lf 1080962877085319220) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658223678075989245982) (lf 936838887815544840) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17114816731) (lf 122058407919676) (lf 17114816731) (lf 17114816731))) (node (node (lf 12953329817) (lf 878297596123529256) (lf 12953329817) (lf 12953329817)) (node (lf 17248559295) (lf 9298023798844391161900) (lf 17248559295) (lf 17248559295)) (node (lf 134705543946405) (lf 8707601870102859120652) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023611969) (lf 14899019870) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1171595) (lf 3522857) (lf 1171595) (lf 1171595)) (node (lf 15906218149) (lf 1008913531800387648) (lf 15906218149) (lf 15906218149)) (node (lf 7449731143) (lf 16577151002) (lf 7449731143) (lf 7449731143)) (node (lf 62129856700463) (lf 8707601874500905631764) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268893331) (lf 3277151) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 7084306412609045069848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241869851) (lf 936825693675814920) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 8191291205416773091360) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454287) (lf 107212988186654) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900736126696767532) (lf 1080981568782991446) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 9371950412022486253726) (lf 891820483057057800) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768237) (lf 936856481612562500) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88253503491431971867082756) (lf 1116999921246863400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1859779) (lf 9297996781644673400884) (lf 1859779) (lf 1859779)) (node (lf 62129454243941) (lf 9445669791436188024844) (lf 62129454243941) (lf 62129454243941)) (lf 141304358969585))))) (node (node (node (node (node (lf 155653) (lf 141304224555201) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 878297596391964716) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 8412670166292385923136) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584161895) (lf 130851279847436) (lf 7584161895) (lf 7584161895))) (node (node (lf 17985536013) (lf 3326251) (lf 17985536013) (lf 17985536013)) (node (lf 130304812884133) (lf 1080971125838446656) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448519) (lf 16577200160) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567638062) (lf 107762072190996) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429708439) (lf 3457381) (lf 14429708439) (lf 14429708439)) (node (lf 516119) (lf 9150341748868272947224) (lf 516119) (lf 516119)) (node (lf 14832853203) (lf 1071933684510195720) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 122056528871456) (lf 8389566517) (lf 8389566517))) (node (node (lf 52231030448159) (lf 95667981738030) (lf 52231030448159) (lf 52231030448159)) (node (lf 103916399665325) (lf 1135030261869674592) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329681) (lf 1062957271447273480) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067049149) (lf 129755526299716) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 3154436131) (lf 1116999921515298860) (lf 3154436131) (lf 3154436131)) (node (lf 5436399625) (lf 9298276037806919712880) (lf 5436399625) (lf 5436399625)) (node (lf 7449976939) (lf 720654012684435470) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842271574514024582) (lf 3522875) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953444525) (lf 1080987065200279648) (lf 12953444525) (lf 12953444525)) (node (lf 14430150867) (lf 107764152860740) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 130851816718356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101165808427158) (lf 3506547) (lf 101165808427158) (lf 101165808427158)) (node (lf 4362543157) (lf 8855446045267516456984) (lf 4362543157) (lf 4362543157)) (node (lf 1567320846489067610) (lf 990873288056143880) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1040503) (lf 7674728330355460833316) (lf 1040503) (lf 1040503))) (node (node (lf 122606218043535) (lf 126454307315814) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 9150359772062875484200) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345375905) (lf 15838576648) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445872510601273245884) (lf 13288407110) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483134469) (lf 3178773) (lf 2483134469) (lf 2483134469)) (node (lf 11342766245) (lf 1144021519413788718) (lf 11342766245) (lf 11342766245)) (node (lf 1794253) (lf 12013338632) (lf 1794253) (lf 1794253)) (node (lf 62129722662957) (lf 108861181181966) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (node (lf 16174817449) (lf 1117019164512288870) (lf 16174817449) (lf 16174817449)) (node (lf 121510330785989) (lf 114357196095568) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248952529) (lf 108861986488346) (lf 17248952529) (lf 17248952529))) (node (node (lf 8043618171440365453450) (lf 3441023) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 864785696924631084) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 846764694902669320) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 140754200477880) (lf 140748495257636) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1297089473536073752) (lf 864777999202385950) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 17114325179) (lf 8264925065921484406828) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971973) (lf 81373255860236) (lf 59930430971973) (lf 59930430971973)) (node (lf 9408965512754617893054) (lf 9445723872015111913552) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 1543626759) (lf 1543626759)) (node (lf 3020201997) (lf 1080971125435793466) (lf 3020201997) (lf 3020201997)) (node (lf 14832738501) (lf 882803942785318926) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167084) (lf 1152999578523205646) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 756690509506084888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248573974) (lf 15972884590) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023635) (lf 8707601881097975398432) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 878307490654584856) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026805) (lf 1116994972639232058) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025162911) (lf 1062939679260966920) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 8707863105269526151228) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 878307491728326696) (lf 319523) (lf 319523)) (node (lf 17248559289) (lf 8486529189186280128556) (lf 17248559289) (lf 17248559289)) (node (lf 9003074083391570215076) (lf 107761535320076) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926889525313) (lf 15972810856) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 286727) (lf 9482770506747171569856) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 864785695783780396) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9150593972437638709312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274537) (lf 81373390077966) (lf 7047274537) (lf 7047274537))) (node (node (lf 7527046286980775231620) (lf 3424565) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1135014321366990912) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 936847139790258212) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485287) (lf 108861583835156) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 31338296188937) (lf 3260781) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564857) (lf 7084324427007554584600) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 846754799297871880) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 140748226822176) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882882575) (lf 107214867234874) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557138605) (lf 1080990364876013670) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332555735073) (lf 999907975236206600) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224653533) (lf 8707854102468317904964) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335435) (lf 3178765) (lf 1335435) (lf 1335435)) (node (lf 11745419399) (lf 1144021519279570988) (lf 11745419399) (lf 11745419399)) (node (lf 7046995977) (lf 98415686025224) (lf 7046995977) (lf 7046995977)) (node (lf 16040960235) (lf 7674584203072756809742) (lf 16040960235) (lf 16040960235))) (node (node (lf 1319053) (lf 3350935) (lf 1319053) (lf 1319053)) (node (lf 1433769) (lf 1117015865977405536) (lf 1433769) (lf 1433769)) (node (lf 8043744303020015894674) (lf 936857579513495603) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084186193) (lf 87971265249306) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 50029859659795) (lf 3408249) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543145) (lf 756691609286148126) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218715) (lf 1071938082556772360) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089207) (lf 7674737337554715590692) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843104918) (lf 131954482839664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 7822284270745919422504) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564843680) (lf 122052770775048) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 115457138711704186634616894) (lf 8191345269503022563398) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630814725) (lf 3326229) (lf 4630814725) (lf 4630814725)) (node (lf 7181033517) (lf 1026927929504596020) (lf 7181033517) (lf 7181033517)) (node (lf 1794255) (lf 140749501890568) (lf 1794255) (lf 1794255)) (node (lf 13429734148749317144620) (lf 8117504219226196017166) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (node (lf 434227) (lf 1117024658312331376) (lf 434227) (lf 434227)) (node (lf 121510330671253) (lf 1153035865829670992) (lf 121510330671253) (lf 121510330671253)) (node (lf 958515) (lf 936833391868379162) (lf 958515) (lf 958515))) (node (node (lf 103914654638235) (lf 10470121539) (lf 103914654638235) (lf 103914654638235)) (node (lf 4094124059) (lf 1116987276057837612) (lf 4094124059) (lf 4094124059)) (node (lf 9298154428528259072156) (lf 999887084514967560) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523833403) (lf 882808888037507132) (lf 8523833403) (lf 8523833403))) (node (node (lf 12953329823) (lf 1080950781316562974) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (node (lf 107598678058756990325784612) (lf 7674566187574735667212) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023841377) (lf 1153035862406922320) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 1135014320964337722) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 9530433550) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007367613317292) (lf 7674566191972782178324) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230220957683957892) (lf 3195229) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 864776900563173400) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 129754385449064) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056371) (lf 7674728328156437577760) (lf 2056371) (lf 2056371))) (node (node (lf 6936696433977169445004) (lf 1080947482781679640) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860085) (lf 1026926278626541632) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 891816085010481160) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492573) (lf 8117459212916736180292) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1017911383462019235) (lf 1008913530189774888) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 565315) (lf 9297996778346138517550) (lf 565315) (lf 565315)) (node (lf 108203214755541699262988326) (lf 7674737324360576057356) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926620958785) (lf 140753461313646) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 1008900883859898412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575865442498) (lf 9372026958916594040896) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032805) (lf 7674539167076483022862) (lf 8121032805) (lf 8121032805))) (node (node (lf 43433863667727) (lf 3359031) (lf 43433863667727) (lf 43433863667727)) (node (lf 7449468943) (lf 1080980471888609364) (lf 7449468943) (lf 7449468943)) (node (lf 16040714383) (lf 882808893070671932) (lf 16040714383) (lf 16040714383)) (node (lf 8855513644349823500462) (lf 8191291198819703324692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330428900450345598984) (lf 3285391) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564851) (lf 9150359763266782461976) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 78072305008648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549861) (lf 9445732852826087604256) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282395) (lf 116558702665812) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472861) (lf 1144050655263965304) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212113) (lf 13959299080) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664527037) (lf 1062957271447568452) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 1008913530592428078) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 107764152565768) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 103363622961166) (lf 16846282987) (lf 16846282987))) (node (node (lf 114359947870348) (lf 3506497) (lf 114359947870348) (lf 114359947870348)) (node (lf 1974447) (lf 1144037463741677664) (lf 1974447) (lf 1974447)) (node (lf 46734814781461) (lf 13289021510) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107217) (lf 7231970438291049119770) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1270064574955216914) (lf 3506553) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 8120639529) (lf 1008898685977493544) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 891797393312530440) (lf 139103053766813) (lf 139103053766813)) (node (lf 13872528070710259515448) (lf 8191291207615796346916) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1318945) (lf 138551552606332) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 8855464068462118993960) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 129749620686856) (lf 15504023779) (lf 15504023779)) (node (lf 141304358887647) (lf 120960238452816) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 11074183301) (lf 11074183301)) (node (lf 7181131823) (lf 1144021519816441908) (lf 7181131823) (lf 7181131823)) (node (lf 1925315) (lf 936847138179645452) (lf 1925315) (lf 1925315)) (node (lf 139104396091627) (lf 120955809267726) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182981059645284720658) (lf 3178833) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1482931) (lf 1144046256076603504) (lf 1482931) (lf 1482931)) (node (lf 990909030104334484) (lf 14899142750) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 679987) (lf 10335617050) (lf 679987) (lf 679987))) (node (node (lf 121506572230805) (lf 107212853936152) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559963) (lf 837768497206870068) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 846766893925957640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 8707755018878469062716) (lf 16980599003) (lf 16980599003))) (node (node (lf 12953329821) (lf 774711504212951080) (lf 12953329821) (lf 12953329821)) (node (lf 11806492703664705601592) (lf 8264979109117012951084) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134706081079493) (lf 7231862344203410636812) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023808577) (lf 129757136912476) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2751668233) (lf 3326245) (lf 2751668233) (lf 2751668233)) (node (lf 59927477723149) (lf 954870336271843392) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449747535) (lf 12013699092) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 7231862348601457147924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1677910023) (lf 3342685) (lf 1677910023) (lf 1677910023)) (node (lf 6936804533563976614036) (lf 1116978479696379928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 720652908340805640) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 108862389141536) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8117414155484147122316) (lf 1135014318682636312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311917) (lf 1144019868938387520) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194702) (lf 103361072824328) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 114362363281476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528357437477) (lf 1080956278874701864) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 9371981913024715604014) (lf 1614019) (lf 1614019)) (node (lf 1108016365720846502) (lf 8191291194421656813580) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 141304359002353)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 2751782947) (lf 1035935128222482476) (lf 2751782947) (lf 2751782947)) (node (lf 5436399685) (lf 8855446078252865290324) (lf 5436399685) (lf 5436399685)) (node (lf 66528037642281) (lf 9445426598155821203470) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1216014783430770703) (lf 3522871) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16040452239) (lf 1135024763170685014) (lf 16040452239) (lf 16040452239)) (node (lf 15101206735) (lf 936856486645727300) (lf 15101206735) (lf 15101206735)) (node (lf 62129856946281) (lf 120956211920916) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828750302635278484) (lf 3359091) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564823) (lf 6862999526919656341528) (lf 1564823) (lf 1564823)) (node (lf 68725718605909) (lf 882786895388639240) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443547829) (lf 7231970443788607258660) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076311) (lf 123155772080195) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905906333) (lf 7084324435803647606824) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345490593) (lf 1153035862406725640) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131196) (lf 8191291226307494019142) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378440740) (lf 1116999921649516590) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 876635) (lf 417800) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 107761669537806) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1812127763) (lf 3195205) (lf 1812127763) (lf 1812127763)) (node (lf 1581229) (lf 1117018065000661092) (lf 1581229) (lf 1581229)) (node (lf 12544308438262509879364) (lf 13960110160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194321) (lf 107762474844186) (lf 16175194321) (lf 16175194321))) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 1116985077034582056) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218701) (lf 84669374873608) (lf 139103322218701) (lf 139103322218701)) (node (lf 140754200477940) (lf 122056797306916) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 53330676293657) (lf 774706006654812190) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 9150666016837537234984) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 7674485122781442850828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099734106334) (lf 130855843250256) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3244315) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965354530) (lf 1008908580441292858) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8634058124478226382986) (lf 16577036300) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104396091597) (lf 130851414065166) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 1144050654123114616) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 974952) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007267) (lf 1062934181703385114) (lf 2007267) (lf 2007267))) (node (node (lf 103914654638229) (lf 783709907374686232) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 1116991674104348724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 11006148616) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816699) (lf 12617318460) (lf 17114816699) (lf 17114816699))) (node (node (lf 15100813465) (lf 878300894658461736) (lf 15100813465) (lf 15100813465)) (node (lf 12953559225) (lf 8412724198492798189612) (lf 12953559225) (lf 12953559225)) (node (lf 1099008066820260036) (lf 7231970430594467725324) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70926889590897) (lf 129757271130206) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1269899) (lf 3162411) (lf 1269899) (lf 1269899)) (node (lf 12684992653) (lf 1026926277485690944) (lf 12684992653) (lf 12684992653)) (node (lf 5302181903) (lf 936847139521822752) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324271) (lf 7231970434992514236436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671562903) (lf 3318163) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 8264898033328603856920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376087579) (lf 9395339272) (lf 6376087579) (lf 6376087579)) (node (lf 8121131093) (lf 936836690403262496) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165851) (lf 92369446854696) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900734477227950124) (lf 1026943870812586080) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1843297) (lf 936856480001851400) (lf 1843297) (lf 1843297)) (node (lf 141304224768221) (lf 8707800059272789360708) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274414894044227608610) (lf 1134999474403246120) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 120955675049996) (lf 66527500755045) (lf 66527500755045)) (lf 141304358772929))))) (node (node (node (node (node (lf 286725) (lf 141303419248833) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 878300894926897196) (lf 99517413531813) (lf 99517413531813)) (node (lf 954875284410613892) (lf 9150539929242110165056) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243881) (lf 140746884644876) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 147337511018500) (lf 3440943) (lf 147337511018500) (lf 147337511018500)) (node (lf 130303739076749) (lf 1116998270033264704) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 846775147242684452) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 8117450179329202356244) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (node (lf 319511) (lf 9371702677753190219800) (lf 319511) (lf 319511)) (node (lf 16846135515) (lf 666610811518697480) (lf 16846135515) (lf 16846135515)) (node (lf 7852564565) (lf 10738270240) (lf 7852564565) (lf 7852564565))) (node (node (lf 17044242358287) (lf 98966516621364) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665309) (lf 1144037461124431968) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332689952801) (lf 1153029265336860680) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719085) (lf 130855037943876) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 1135001673426501676) (lf 15503532199) (lf 15503532199)) (node (lf 7047012361) (lf 9372063014101892137072) (lf 7047012361) (lf 7047012361)) (node (lf 893035) (lf 8707583856803861233678) (lf 893035) (lf 893035))) (node (node (lf 1171597) (lf 3178813) (lf 1171597) (lf 1171597)) (node (lf 1433773) (lf 1080987063388209219) (lf 1433773) (lf 1433773)) (node (lf 14698586323) (lf 135802840219716) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202577) (lf 140747421515796) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 101165808427156) (lf 3539315) (lf 101165808427156) (lf 101165808427156)) (node (lf 3825639465) (lf 9150593950447406153752) (lf 3825639465) (lf 3825639465)) (node (lf 1567320846287716436) (lf 999880487445102600) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 974951) (lf 107763145932836) (lf 974951) (lf 974951))) (node (node (lf 122608365592719) (lf 126456924700774) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298010295745849426076) (lf 9371720700947792756776) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1013431976714698912) (lf 15972810760) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2089087) (lf 129755660517446) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3195157) (lf 4630618117) (lf 4630618117)) (node (lf 12416524453) (lf 878307492533633076) (lf 12416524453) (lf 12416524453)) (node (lf 1925325) (lf 16576741384) (lf 1925325) (lf 1925325)) (node (lf 68727060930605) (lf 8191246159524894654478) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161240211) (lf 3162439) (lf 14161240211) (lf 14161240211)) (node (lf 1974441) (lf 1135033559263707238) (lf 1974441) (lf 1974441)) (node (lf 121510330785941) (lf 135803645526096) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011731837136) (lf 891797395594592282) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 8043618172539877081226) (lf 3539327) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 954857689472204844) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 882793492458504200) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2056315) (lf 1062939679261524004) (lf 2056315) (lf 2056315))) (node (node (lf 10805829789) (lf 963857191004717086) (lf 10805829789) (lf 10805829789)) (node (lf 12819226783) (lf 9150368781461153497132) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971941) (lf 8707529812508821061644) (lf 59930430971941) (lf 59930430971941)) (node (lf 2105473) (lf 999913473465630800) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3178785) (lf 2617368583) (lf 2617368583)) (node (lf 7315234853) (lf 1116994971498381370) (lf 7315234853) (lf 7315234853)) (node (lf 15906480325) (lf 936847138313863182) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 7231817312605183361044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822122132367603810436) (lf 3490135) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568007182266614972436) (lf 774704908015599640) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038389123694614) (lf 16577839214) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 7231970441589584003104) (lf 2023603) (lf 2023603))) (node (node (lf 121506572181645) (lf 1008889888743620632) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026797) (lf 954868684588482624) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862863) (lf 1071946878649925640) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889607277) (lf 1062952873401057340) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 811043) (lf 954870334661230632) (lf 811043) (lf 811043)) (node (lf 17248559265) (lf 9150611975841031946284) (lf 17248559265) (lf 17248559265)) (node (lf 1099008066820014244) (lf 8117450174931155845132) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 70926889394241) (lf 17180917864) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 548871) (lf 9482770506746634698944) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 878307491996762156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 9150611986836148224064) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 666610817155891214) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3473717) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 1144019867797536832) (lf 3154436111) (lf 3154436111)) (node (lf 13893165199) (lf 11006828580) (lf 13893165199) (lf 13893165199)) (node (lf 131407411994799) (lf 891794097059708948) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330320810210796666888) (lf 3309933) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515687) (lf 8264916047727113371672) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 882783596853706760) (lf 14967070875) (lf 14967070875)) (node (lf 16712114405) (lf 8191345248612301635616) (lf 16712114405) (lf 16712114405))) (node (node (lf 52231030431759) (lf 105563586388032) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557138589) (lf 1117019161895043174) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313249) (lf 108858631045128) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224653501) (lf 8781641078763290329156) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3195149) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 837765197531136046) (lf 15503581351) (lf 15503581351)) (node (lf 7047094281) (lf 98415820259336) (lf 7047094281) (lf 7047094281)) (node (lf 15906726115) (lf 90169483231246) (lf 15906726115) (lf 15906726115))) (node (node (lf 14027071629) (lf 3375425) (lf 14027071629) (lf 14027071629)) (node (lf 16174669993) (lf 1135030260728823904) (lf 16174669993) (lf 16174669993)) (node (lf 1744981) (lf 936857586157355078) (lf 1744981) (lf 1744981)) (node (lf 70926084153425) (lf 7231862351899992031258) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543129) (lf 774706007795662878) (lf 4362543129) (lf 4362543129)) (node (lf 123709890977949) (lf 738675003700232200) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023655) (lf 108862657576996) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843104910) (lf 136349911965816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 8265006128515753967656) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214430625952) (lf 1062971565098647560) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 115457101795695841518534718) (lf 990900776652734534) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 10000375941) (lf 10000375941)) (node (lf 3959791651) (lf 1080971125033140276) (lf 3959791651) (lf 3959791651)) (node (lf 1925327) (lf 806222408020246540) (lf 1925327) (lf 1925327)) (node (lf 13429788193594314407980) (lf 8191291195521168441358) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 46732801155093) (lf 3260747) (lf 46732801155093) (lf 46732801155093)) (node (lf 483379) (lf 1117024662070427760) (lf 483379) (lf 483379)) (node (lf 134705007206549) (lf 14765416540) (lf 134705007206549) (lf 134705007206549)) (node (lf 974931) (lf 8707800036183045177370) (lf 974931) (lf 974931))) (node (node (lf 121506840682651) (lf 92368305414184) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341787) (lf 1135001674567352364) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976408625308) (lf 87967909806088) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8255266875) (lf 8707746011679214305340) (lf 8255266875) (lf 8255266875))) (node (node (lf 15100813471) (lf 1116979578335592478) (lf 15100813471) (lf 15100813471)) (node (lf 35738222010401) (lf 8264952087519248678956) (lf 35738222010401) (lf 35738222010401)) (node (lf 130307497681093) (lf 87970325725196) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841345) (lf 9445795929609149972560) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 1144016569262653498) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480269) (lf 98415820996622) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 87970862596116) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 3244381) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 1008892088639291416) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951382) (lf 130853897093224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 107762877497376) (lf 1859795) (lf 1859795))) (node (node (lf 8117288054694580748428) (lf 1080947480969371672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860077) (lf 1035933477881299008) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099679) (lf 12616957960) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492541) (lf 8191246189211708604484) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1351717) (lf 1026913083346157608) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 108861046964236) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926084087873) (lf 999920070535397468) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 1008900880973979692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963883583311200390) (lf 9298276011418640646208) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500738601) (lf 84671925010446) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1215997190170861574) (lf 3408183) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11142328850567594819598) (lf 1135023667417153620) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712209) (lf 12617932860) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 936830093333495828) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428900450345582600) (lf 3309935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466535) (lf 9297933715856727310360) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 720657306387382280) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 1062937480238268448) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326811) (lf 116561320050772) (lf 122606352326811) (lf 122606352326811)) (node (lf 103915996946589) (lf 1144052854287220860) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490653) (lf 999913472794427400) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664395965) (lf 1071964470836527172) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1080959577409585198) (lf 57727112241161) (lf 57727112241161)) (node (lf 876623) (lf 114361222430728) (lf 876623) (lf 876623)) (node (lf 1126030764565946594) (lf 846754802251038734) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (node (lf 12953428137) (lf 1035953271707844708) (lf 12953428137) (lf 12953428137)) (node (lf 64327672045637) (lf 16577511494) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194349) (lf 103364428267546) (lf 16175194349) (lf 16175194349))) (node (node (lf 1270064576834289691) (lf 3539321) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12953526453) (lf 1026913084487008296) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928845) (lf 936833390257324040) (lf 123709890928845) (lf 123709890928845)) (node (lf 13872496543863466164280) (lf 936838889426518052) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 35736342749209) (lf 139648446849150) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 9150611973642008690728) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 130849266532360) (lf 15772459235) (lf 15772459235)) (node (lf 141304358756543) (lf 122059750096976) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 1342104577880981538) (lf 864793392365174842) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925339) (lf 9395658764) (lf 1925339) (lf 1925339)) (node (lf 139104127639781) (lf 122055320911886) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10182981059645083369476) (lf 3211601) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1532083) (lf 1144046259834699888) (lf 1532083) (lf 1532083)) (node (lf 1098999269653364884) (lf 16577708126) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395718072385586) (lf 129752707727386) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 711652313336627224) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 864790094971142196) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186910) (lf 882795691481792520) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 16980598971) (lf 114361826410556) (lf 16980598971) (lf 16980598971))) (node (node (lf 15100813469) (lf 878296496611885096) (lf 15100813469) (lf 15100813469)) (node (lf 96718788228421268288241696) (lf 9297996777246626889772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134706081079461) (lf 7674584201973245181964) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023743073) (lf 130856648556636) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9740061028098481635332) (lf 3424553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12684992677) (lf 963875882702389312) (lf 12684992677) (lf 12684992677)) (node (lf 5436465167) (lf 9933086740) (lf 5436465167) (lf 5436465167)) (node (lf 62129856897071) (lf 7674584206371291693076) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5838675991) (lf 3162463) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424759972) (lf 6346436649659320827928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 846753699786227720) (lf 6376104027) (lf 6376104027)) (node (lf 2007157) (lf 114359947362336) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615890572) (lf 1143997877564981272) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570810925) (lf 1008922875233304660) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 1062952873400696840) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419772) (lf 8117504248913009967172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 55528894308389) (lf 1080971124227833896) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 9298276001523035996206) (lf 1630403) (lf 1630403)) (node (lf 1108012517094375590) (lf 936825695286984716) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 141304359002337)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 1080958476085649452) (lf 3154452519) (lf 3154452519)) (node (lf 7047012421) (lf 9150621013826612281444) (lf 7047012421) (lf 7047012421)) (node (lf 7584161833) (lf 6051252710184853962766) (lf 7584161833) (lf 7584161833))) (node (node (lf 9961593105864873598982) (lf 3359035) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458745999) (lf 1144031962425442390) (lf 131404458745999) (lf 131404458745999)) (node (lf 16175079633) (lf 13154803780) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202605) (lf 122055723565076) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 87971199107220) (lf 3391859) (lf 87971199107220) (lf 87971199107220)) (node (lf 1368215) (lf 8264952076524132401176) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 891794094777597960) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443416757) (lf 103365099356196) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 123158389817440) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084401006900703232156) (lf 8264916056523206393896) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345474257) (lf 14764703752) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513900345000124) (lf 936857581124190278) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3260687) (lf 2483101701) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 1135002772938129454) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1486246157188972610) (lf 1466376) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 59930565189677) (lf 8191237152325639897102) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5570256915) (lf 3227973) (lf 5570256915) (lf 5570256915)) (node (lf 16174817453) (lf 1135032463510175844) (lf 16174817453) (lf 16174817453)) (node (lf 12544200348022960848916) (lf 13959618640) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419347153) (lf 882790196339834906) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6862900449933387776138) (lf 3416479) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526425) (lf 783720903631814700) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 1062934181702746120) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284664) (lf 11006705700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1297071879269629976) (lf 774706001822973982) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 17114341567) (lf 9298239969427482083368) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106302) (lf 140751448047696) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3277083) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966965370914) (lf 1008913531397734458) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027432133) (lf 98415686778892) (lf 14027432133) (lf 14027432133)) (node (lf 139104127590605) (lf 140747018862606) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538930286629) (lf 1144050657881211000) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 2023528) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 7231862355198526914592) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682645) (lf 878300893584719896) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126003273486450842) (lf 864793393506025530) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862875) (lf 990882084149297160) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846250171) (lf 129754989428796) (lf 16846250171) (lf 16846250171))) (node (node (lf 8265006124671624773784) (lf 837761898996252712) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953559201) (lf 8855446056262632734764) (lf 12953559201) (lf 12953559201)) (node (lf 1099008066820260004) (lf 103363488743436) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889590881) (lf 130856782774366) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1155085) (lf 3195179) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 1026927930309902400) (lf 15906349229) (lf 15906349229)) (node (lf 7449862223) (lf 10737836064) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 103364025614356) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893319) (lf 3342687) (lf 10268893319) (lf 10268893319)) (node (lf 466983) (lf 8412471985918548705304) (lf 466983) (lf 466983)) (node (lf 6107586587) (lf 999876089398525960) (lf 6107586587) (lf 6107586587)) (node (lf 8121131061) (lf 8707800039481580060704) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022421519) (lf 107213659275304) (lf 18144022421519) (lf 18144022421519)) (node (lf 11658900736126696718380) (lf 1035951070067343456) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 53332690051153) (lf 13153894408) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768189) (lf 120959433146436) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88255274378863047984037892) (lf 1135014319756378152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6778691653) (lf 8265006135112823734324) (lf 6778691653) (lf 6778691653)) (node (lf 7047274597) (lf 122055186694156) (lf 7047274597) (lf 7047274597)) (lf 141304224751857))))) (node (node (node (node (node (lf 548869) (lf 9482770506747171700960) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 837764098019508268) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 8412724209487914467392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032807) (lf 1062926485121990668) (lf 8121032807) (lf 8121032807))) (node (node (lf 10537246853) (lf 3375413) (lf 10537246853) (lf 10537246853)) (node (lf 130304812884109) (lf 1116999922857476160) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040730831) (lf 882803944261713956) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 882786897804951572) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18143619768329) (lf 3178861) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730989123072213014) (lf 6641602569237720039448) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 693632409685573640) (lf 14832853147) (lf 14832853147)) (node (lf 7852564533) (lf 129753110380576) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870927) (lf 107214464581684) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 1080989265364385892) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 13288128520) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719069) (lf 140750642741316) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 1135014320024813612) (lf 11745419427) (lf 11745419427)) (node (lf 7047094341) (lf 9372081028500401651824) (lf 7047094341) (lf 7047094341)) (node (lf 909419) (lf 9445453619753585475598) (lf 909419) (lf 909419))) (node (node (lf 1319055) (lf 3277117) (lf 1319055) (lf 1319055)) (node (lf 16174669997) (lf 1080987068958376032) (lf 16174669997) (lf 16174669997)) (node (lf 14698602707) (lf 1062957276212330564) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186217) (lf 8707863083279293595668) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 9298239960631389061144) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846489067604) (lf 81370839941128) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 974935) (lf 8117450188125295378468) (lf 974935) (lf 974935))) (node (node (lf 7010483411371519295630) (lf 131951865454704) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808193998979228) (lf 8264925063722461151272) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564941984) (lf 17180917768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023726687) (lf 130855172161606) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2483200005) (lf 3227925) (lf 2483200005) (lf 2483200005)) (node (lf 101166412513444) (lf 1008905281906409524) (lf 101166412513444) (lf 101166412513444)) (node (lf 1679499) (lf 129754385448968) (lf 1679499) (lf 1679499)) (node (lf 68726792429613) (lf 891790798524825614) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7748434236364146507923) (lf 3375433) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1974465) (lf 1135033563021803622) (lf 1974465) (lf 1974465)) (node (lf 117112149942421) (lf 1062963873282097232) (lf 117112149942421) (lf 117112149942421)) (node (lf 974965) (lf 114359544709146) (lf 974965) (lf 974965))) (node (node (lf 88521223397525) (lf 3211649) (lf 88521223397525) (lf 88521223397525)) (node (lf 9150449853405299277976) (lf 1008900885000749100) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344028) (lf 936836688792256520) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8523849851) (lf 107764756545596) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805829785) (lf 1008893187278503966) (lf 10805829785) (lf 10805829785)) (node (lf 17114325167) (lf 9371729710346070769708) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 7674539165976971395084) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841401) (lf 9445732879214366670928) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4764852231) (lf 3211553) (lf 4764852231) (lf 4764852231)) (node (lf 4094009357) (lf 1116999922454822970) (lf 4094009357) (lf 4094009357)) (node (lf 13758931085) (lf 9529876494) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368015970476) (lf 84672327663636) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230220957885309074) (lf 3539287) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 783712107270357016) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 17181335680) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 103364830920736) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730837) (lf 1026904287253135384) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311931) (lf 963875883843240000) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025097375) (lf 1153011673150554120) (lf 123710025097375) (lf 123710025097375)) (node (lf 68727732019293) (lf 7674737355146901635140) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11208532131) (lf 963877533915988008) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545760) (lf 8855473077860397006892) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 882782499758440460) (lf 1892455) (lf 1892455)) (node (lf 70926621089889) (lf 130857722298476) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 286739) (lf 9482770504547611443392) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 954857688331354156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912925767) (lf 9150666030031676768320) (lf 6912925767) (lf 6912925767)) (node (lf 7584161893) (lf 8707529813608332689422) (lf 7584161893) (lf 7584161893))) (node (node (lf 25840603750407) (lf 3506485) (lf 25840603750407) (lf 25840603750407)) (node (lf 7449468967) (lf 1144021520621748288) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 98417297391652) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 114359142055956) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330428900450345598996) (lf 3342701) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 8412490000317058220056) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 936826793187459080) (lf 14698569883) (lf 14698569883)) (node (lf 16712114389) (lf 9445723845626832846880) (lf 16712114389) (lf 16712114389))) (node (node (lf 86441664369572614550798358) (lf 105563585798208) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472885) (lf 1117024659453182064) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010214945) (lf 1071965570347876360) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224522429) (lf 999906876395864132) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 864786795295408174) (lf 15503515783) (lf 15503515783)) (node (lf 1477237857751449668) (lf 98417296834568) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16846266603) (lf 8191093037137563779086) (lf 16846266603) (lf 16846266603))) (node (node (lf 1712269) (lf 3408193) (lf 1712269) (lf 1712269)) (node (lf 1581231) (lf 1135030264486920288) (lf 1581231) (lf 1581231)) (node (lf 51132995625029) (lf 936857582130823238) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242088) (lf 7674584209669826576410) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120705081) (lf 1008893188419354654) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766869) (lf 846761396367736840) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023639) (lf 114360215797796) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843072142) (lf 136352529350776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 8412580081105698816040) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 1071978764487606280) (lf 6913040483) (lf 6913040483)) (node (lf 141304358985967) (lf 999907975907491910) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 11074117765) (lf 11074117765)) (node (lf 7181131821) (lf 1116999922052169780) (lf 7181131821) (lf 7181131821)) (node (lf 1695883) (lf 846775145632071692) (lf 1695883) (lf 1695883)) (node (lf 13429788191944845590572) (lf 936826794798612494) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182836929063844724740) (lf 3293515) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 417827) (lf 1135039056821846128) (lf 417827) (lf 417827)) (node (lf 134704470204565) (lf 14764925020) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007699) (lf 120956614574106) (lf 1007699) (lf 1007699))) (node (node (lf 86322065875085) (lf 94567328669740) (lf 86322065875085) (lf 86322065875085)) (node (lf 8254873627) (lf 1008901984512376878) (lf 8254873627) (lf 8254873627)) (node (lf 1826911) (lf 1062937480237678600) (lf 1826911) (lf 1826911)) (node (lf 17114833147) (lf 9445615774628938547260) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805813401) (lf 1134993976845107230) (lf 10805813401) (lf 10805813401)) (node (lf 70922862567457) (lf 9297969755648862617644) (lf 70922862567457) (lf 70922862567457)) (node (lf 130307497681061) (lf 8191075021639542636556) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023808625) (lf 122060555403356) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 1144021520219095098) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465223) (lf 936847138716516372) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 720657311219318804) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 1026906487148806168) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108003719927611542) (lf 639588113840177160) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859763) (lf 8117450185926272122912) (lf 1859763) (lf 1859763))) (node (node (lf 8117414157133615939732) (lf 1116976279800709144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221977645) (lf 1080969474155085888) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612319) (lf 990895278289027080) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889361469) (lf 891820485338775620) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 29139809902627) (lf 1026927928699289640) (lf 29139809902627) (lf 29139809902627)) (node (lf 680003) (lf 9298023799943902789678) (lf 680003) (lf 680003)) (node (lf 131407143297191) (lf 8707754992490189996044) (lf 131407143297191) (lf 131407143297191)) (node (lf 116061638510497148659695712) (lf 9445732885811436437596) (lf 116061638510497148659695712) (lf 116061638510497148659695712))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 1008913530458210348) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035941177349128326) (lf 9372062987713613070400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258153) (lf 8191048001141289992206) (lf 7047258153) (lf 7047258153))) (node (node (lf 1216014782356905990) (lf 3424567) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11745419407) (lf 1026938375871692886) (lf 11745419407) (lf 11745419407)) (node (lf 7584096337) (lf 12617441340) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762097385646) (lf 8707800032884510294036) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466519) (lf 8264925054926368129048) (lf 1466519) (lf 1466519)) (node (lf 53332555817045) (lf 738671705165299720) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549813) (lf 1153009474127855648) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365609119) (lf 117658214293590) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971885) (lf 6641602572536254922782) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212065) (lf 114356189265928) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104127525053) (lf 114362497499206) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 1080971124630487086) (lf 31338833158153) (lf 31338833158153)) (node (lf 745539) (lf 114357195898888) (lf 745539) (lf 745539)) (node (lf 1941613) (lf 8707709957593427836942) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 1417385) (lf 1080989264223535204) (lf 1417385) (lf 1417385)) (node (lf 51132995510293) (lf 1062958375723958342) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363537) (lf 8707709964190497603610) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1270064576834265106) (lf 3187075) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12416622761) (lf 1035920283741765672) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 10334978056) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872528070710259417144) (lf 9445669804630327558180) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 53328528793625) (lf 139651064234110) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 8855473075661373751336) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 140746079141896) (lf 15772475619) (lf 15772475619)) (node (lf 140204578824415) (lf 13959495760) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13221798021) (lf 3162395) (lf 13221798021) (lf 13221798021)) (node (lf 1342130966160048162) (lf 878307492936286266) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794187) (lf 12013633548) (lf 1794187) (lf 1794187)) (node (lf 130307900350637) (lf 9530310670) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10182981059645284720644) (lf 3293521) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1466531) (lf 1135043454868357240) (lf 1466531) (lf 1466531)) (node (lf 1098995421161226388) (lf 852019) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023669) (lf 130852219371546) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230797) (lf 756688309610414104) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844221082) (lf 1008905283047260212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664121374) (lf 891802890870751240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 120958896275516) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454621) (lf 783718703467708456) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806492703664705568800) (lf 8265006130714777223212) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 130307497435301) (lf 90169349013516) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023743041) (lf 140752253354076) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1155211) (lf 3457321) (lf 1155211) (lf 1155211)) (node (lf 11611185293) (lf 1008911878976176192) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 10335739930) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574767) (lf 90169885884436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838725143) (lf 3211615) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 6420223625954293252120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255152219) (lf 882782497342062600) (lf 8255152219) (lf 8255152219)) (node (lf 8389599349) (lf 8117504229121800667168) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 86871888715806) (lf 1302559) (lf 1302559)) (node (lf 11658630518499585720364) (lf 1008923974744932438) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 9371954918371161129118) (lf 1071960072789655560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658288700) (lf 8191291225207982391364) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528894341157) (lf 1116985075893731368) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 7084387492795500675124) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 8707800028486463782924) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 141304359002305)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 2751782919) (lf 1080971124496269356) (lf 2751782919) (lf 2751782919)) (node (lf 4765294601) (lf 9150666049822886068324) (lf 4765294601) (lf 4765294601)) (node (lf 8121032745) (lf 7674566188674247294990) (lf 8121032745) (lf 8121032745))) (node (node (lf 11745353871) (lf 3391803) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664227982) (lf 1026943873429831776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080987069898670284) (lf 13154312260) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 9932963860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 828750302635278484) (lf 3424627) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023575) (lf 8265006119719660945432) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861204) (lf 936830091722391560) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9298276040562678857908) (lf 846766896878944292) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606218076303) (lf 125354795688036) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697964) (lf 8486276985408123666472) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709890896033) (lf 14898937864) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872513899808129212) (lf 120959567364166) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 1135014320159031342) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695949) (lf 974856) (lf 1695949) (lf 1695949)) (node (lf 68726792478765) (lf 882783599270068238) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10403094675) (lf 3260741) (lf 10403094675) (lf 10403094675)) (node (lf 1974445) (lf 1144039662764933220) (lf 1974445) (lf 1974445)) (node (lf 12544308438262509879316) (lf 16577593424) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248952557) (lf 8707745992987516633114) (lf 17248952557) (lf 17248952557))) (node (node (lf 8043492070650799079562) (lf 3359103) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 810742501396086828) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 1071941381091704840) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 129753378816036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1297089471455674392) (lf 783713205909569566) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12819325103) (lf 9372026945722454507560) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 7231790286609372577804) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445881521099733975230) (lf 8191345275000580702288) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3293467) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 1026922978950807610) (lf 1417261) (lf 1417261)) (node (lf 14832771277) (lf 1062947927746248716) (lf 14832771277) (lf 14832771277)) (node (lf 139104127590573) (lf 999877189581914126) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136316053) (lf 3490133) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 1144052853146370172) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672278) (lf 15839158380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007219) (lf 7674584212968361459744) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638221) (lf 837753102903230488) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004372998078618) (lf 1008908581582143546) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195679) (lf 999889283538255880) (lf 123710025195679) (lf 123710025195679)) (node (lf 16846119099) (lf 130854501072956) (lf 16846119099) (lf 16846119099))) (node (node (lf 1335331) (lf 878304193193394216) (lf 1335331) (lf 1335331)) (node (lf 17248559293) (lf 9150593961442522431532) (lf 17248559293) (lf 17248559293)) (node (lf 1062975421309026468) (lf 8707709956493916209164) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 70926889590849) (lf 140752387571806) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 17985282052) (lf 3244331) (lf 17985282052) (lf 17985282052)) (node (lf 15906218125) (lf 1035935129564659776) (lf 15906218125) (lf 15906218125)) (node (lf 6375989263) (lf 12013797408) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567834702) (lf 8707709960891962720276) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429659287) (lf 3490145) (lf 14429659287) (lf 14429659287)) (node (lf 466967) (lf 8486258962213521129496) (lf 466967) (lf 466967)) (node (lf 8255135771) (lf 76972793364488) (lf 8255135771) (lf 8255135771)) (node (lf 8389566565) (lf 9445669802431304302624) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121423) (lf 94568470110252) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 1080987066341130336) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 999906875724562440) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067180253) (lf 122058944790596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274414894044026257412) (lf 1144021519011135528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 9298023803242437673012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273498665) (lf 9396092940) (lf 57731273498665) (lf 57731273498665)) (lf 141304224751841))))))
set_option maxRecDepth 524288 in
private def p30535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7a887c3150dde17ca886d0fb0172433a42ec91310b91e263d985768efb1df43c486f2a1a71ae434a490d920e243449b88fb10ae20cc869510ba20a0202807c77304e619348078082a21343d4478510785b20b5c01a5105a01e1932881c8fb121a1932880cfcf0b163c0a87fc029003611b404550fd80aa118c2658404a1f7010403f50f9808243de042900f0c9543d647d890ca1e7119c04550f18682048a877c44d08aa15d2080c10109d9421639583c321091efe39587bea1db0b4c06e833905ed436e03d835785aa0d5a838ca690fbe2992546d07121b62a243e38a8ca1b71f4c3ef8adea15742ac5428ad70fc62b2a837c21d20f52aa61468c24906f07848064825906e24dc41241ada1b606b48378aa8939b270c4e787df139943ae2cb854891a3234421e50e9906a22ac46c435787820d5a414c9271051439e4c4836d12fd43964c1897f04922622871c9bf137609244e050c788ae113c2bb909f0ae5431649c89088e7f0d1439f509f80f601e41dd8103034d29de84f8a77218a259284fd09f218e258284fc1bb213d4386016802b0032008422780ff2095437e3e387db15a52b6e56d87c9159543762eb866886a30b341a849d180f601e4187830b034d25061d483af138222444e8493f928224fa86dc1ad15091cf639483430e79436627d81890265435e05c8132a1ab07340ea8976a1a701fc0018132917724e445d50d18f2e1522867c133219b405441548c3906a22ac46150cb91ea24dc469488b925e222a864c0cd05c522764a0889ca18f06e44aa50c5836a06ec4e350c387520eac51650c1a18228a2832c07b070e4192860ca0b0fa6288285fc2250be942f61048664a17726b43e789b4a1731ca439e50b78e521cfa850cacb15b61f5455450518e520d0c39f4aa3878e1a4a42ac85515462b2c3f58a8090ab215482887e714ed41463f487eb15452ac65589050a13b42843f387d115a52ac684e8ab0a16b087451750a793f61f7c4f048918786429a410c82111210b8e16582e2a1671cac3a787ba91bb24f446e50b1931a1fa44d350af93621f7c4c6507d8a7a075c83e50ad85a60e3c19a871705ed41f603d807720f942ae85587df0fb62a02855cacf0fd22a2283fd07f021d2b160d981b52152273a110c0790432088410e8ac5147a1a1c1e3829e847f0ccc390823e90ef245c43b50a980f601e42b481a8a14f01ec16a875b06bd2a6e4d887db134d271607a80f1138906c607a80f1153606c44e74ab1951a1fac55850a5916224b6497892ca1471c4c3ce50a195461f3c558509f836e270a17dc2d305f542763e887d314ed423603d82d52119426e3a7879a847f08fc39a8aad90ee245c49841ad835a2ab43ef8a76835b1f743f58a88835306a418d81aca13306fc84bc82d1272219a84ac7130cb2176c849c6e70f3106c61e481b0a1231c5c3ce48b5904222d2847c5b30bb521464978850a11b0ee41ab41b180f601e408181b0920b245c482491b8e521c4419d873c9047208c48d86d4a117115c22381610a894226444884ea10f16cc2fa4889927a2222842c75b0f7d40a619282cb047208d481482e49127208c4498306a10722c443ac92f10e9409e1839027109942061e8907f90a224bc458507d872605c283dc331047e044c43b891710a541e638d82f8a0731d3c81c879890ab2a143f68aa8903f207c42a41b18ae206c2801c2d5200541de16a872b0eb61bca17ac2d305e90be616982f8a0eb27ec4f087e513d141ce4b289710fca2582838cad715b61f3454250038eb6400a837c7e515ad41b613586250c9941ae3a787bc824303fc0905069961a2c8c3218b208463079c118484992262122833c4a309ad1e8e283813e85e70b4c179479f8f461b643cf506585aa1d541ae50638e5e03fc25184eca0c31ca4386904ca0bf1b9c2ee505d85aa0d5a82dc7150f4130961d583d7060e409c45645e58e5a08a42dc85f28bbf1b6437484d4824b177c36d85e4823b0494187811c98470c2c18c8246981f303c61187cd184941660ae84cb0a89415e38c85da97c32f5c3e98be09ffb048c0cb832087b30f8c1ec8320917b249c45e44e38e4e138a442c0511ff90a5614a8307110a24bc44b441787ea105a3a1c72906861d0a828cadb15521f6454244dba0a20c6c3e044d389a61b7426d50558682414e07f8122a0a31cac27686e90f75413e11285f6a09b0d0c3a0504b81f603e42ba8457006941261a28742a08f08b42d985f2a08b1c3439d5043926e21ea820c5c30c9540fe418903d922623ba81dc03d0b8a08e40fe503984fa1e72440c2930131206e40d8880a06f18ac22d487191f621c281ac5090de540ce808825690fb24e443e503181324046808887ca05f143422d500d80864034040473f8e161cfa816c93d1239231649b88c4a05721ac49c8826a0530c1c44390279282224a812c41f1f51408e08481bea04321ec49b882aa03f019c04c500787921d3c803501d8132406e21a8256a03320ac80bc937106d405649b8856a0272164808c9391071403e48688fb106540360fe886d905e249c436500b8b8a192a47fc90111fd402625084dea00f1cac2b487f50f7d40162478696a0070f0c1af500187861d6c1ad4fff8926028a7fec467080d3fee1d681b907ad3fe619e81d902453fde11285f29feb0c8c16581f706de0b827f9c0ff09d9) (ReplayFast.packedGroup 6 0x11fc0c4809a8b4316842a451f5907220b404051f38c5e47c631686f2a3df038c072871d05e947b6333845b0ec613cc29251eb8e360bea8f4c0b921b1479e131918b8c4e07848c551e5906a23428f1d1610de618bc22d51e18c4e225a8efc627119147763098b3aa3b70fcc232845a81db119407651d188fe47428ecc33b2171475e017821081db175c7a740e781da006c07351d58a1e1bca8e9c4690cc244663c8877f22c2446437951b38c5609e48d951d18312025a8e7c4b701a1473623491cb8f161982497c8331056206c80b892ea393204c8e151c7866e1c7417b51c58ec619828e1c82b0109470602b85d7081546fe1e1875b0f8546f62d985f2a037406c82551bb8fe21e728dcc4810526412a8dbc4a309d946d631591b38d6a19928d8c5bd0cc946be27a8520a35b20d403f516d83be45b28d5c7150f3944962e481e10c9e449412b51a98f6615ca8d3d017012d469642e883d012d468e41c8096a3431d8c3275033a066027231dc63b0a49467e0f08256a05f123c817519d8b7a101a8cdc7190bb94666023820101aa16f4256840aa32f11543c451958b7a1a64325481d8c4a078440e88d0a323464412b519391d214828c8c88311a1463e0a3910ea31b1ba4277518b8526095a8c4c82b010510462f384dd0821461e27a88d0a30b13e409a5183898e1bca8c0c041010945fe02a840aa2fb10ec291517b828e3ff28bcc5d10bb21bca8bbc50d0f1145d625b83fea2e71ecc4065171922a1a0289ad01509f244d40995137a02a13e409b91358022225a897c4f92285443e05f813ea1e700e403f50df88c60154265840a8233016c04b4117822e046419050cf89161052825c05b01314026246806d01453ff605f80e495b713cc464493d8aee24ee3ad83c306b124e60c490d9126f002404b492f8132002c12b492781f63ff2492c0fd2095248e02090ce92431f1485c491f891e44d23c4c48f0f11245e24791369203437c56d44db8e56136a2f5c7250bd50ffe1f583fe89cb1c9c27244df8e4e137a466c72720111cce39087328e6f1c8439b47358e421cd2270c72709c11eae39187aa8f5b1c8c3d647a98e461ea2208c3ed08210b8616582e085cb0b2c17248b785aa44ba451c8b7114521e645b8878915724bc4664895925e225240ec8ab1039220e455888290e722ac439486191562182425c8ab109521064558840919324e4464401592720052435c93910d5239648088e491bf240446f4903922e240a48ec93d123923ee49e893a913f24f444f48a991f622a240bc927102d225e49b8896902724dc40948f5926e23d236ac9250da9233e49186d4919b247c36a48cb92421b5221ec8cd08792326465843c9133233c21e4897919210f2183c899060d225644b8306902b22541834015902a005240ec81d0029206640c8014902f205c00a48139026005280fc47b203d1cfe394873ea17f01dc87944a98e5a42fa080c4a9020141ae395906aa10f1cb484347a380f61e8a824c729209141163949044a09b1ca482650478e5a411a827c72d209d050603d8140827b01ec09e414380f6050a0a2c07b028910661fa841888270fd42094fff80f23ffa051c07901451eee39587ba86bf0b541af435d85aa0d723e1c72b0f851ef639587bc827f01ec09f44ab87ee12aa045c07701151d0639487408e771ca439d440587e610123e0c72b0f81031e16c80c685ef0b4c17b45f58e5a17d22f8c72d0be13fd63838ff49fef1cb47fb45f38e5a17ca2fbc72d0bed10561fa84148b770fe42dd440387e6100a205c3f3081510261f9840883d70b5c0f54ff38e5e3fca275c72f09d513b639784ec89e31cbc278494187e645c2372c6e5221d1ff63fe905092270eb44a0488587e6221247cc91311f1433e05c90cf010945c602b846309921764205516f8916116a8b0c50522c145b62de821084630a5c118491591f624528b5c463080f0fcc20350f98c4a09ac87c516985361a4a8b3c48f0a02165c2ba516591aa458e416807ea05b1c4c3cd42178ee6148a107c3070daa40b444a401d842e007410751618a061bca884d1090c9d457e40d885e91370c1c45b889aa2632034898880e90b324e442c515d805e03a28adc3f308ba1012413c827105b24e4416511987ee116a7a7c3f300ae101a7a4cf490ed63d3a800c07b223123be16a9000917f23bc48988bea2b314042a251578eb21efa8a0c7730c9921ee8a0887aa2ab1634291435b85aa0d6a8a9c6f322760fe422d5151826e003c12d514f89461bca48ec91d0da94536290914b91d62352484c909127223528a2c4632289211649c8844a28b0fcc8a28542a2931324261913aa28f20c443481c2a28b1324261913c908f249c4235143817204da8a0c9371171238e49788e286b30b541ac513f837a215e42b893710c943ae28090eaa27b116c89dc6330c621bca89cc03108b51e262cd8788a26f1ee42bb51358d6e44ce3d986948a6714cc22d51318e161e8282cc46320b144be3aa8358a25b0fe4379512b86f221ec49b88a4a25315fc291512789960392892d043120d448e21990d6a1fb0fcc87e5121895a1492453c913114d20d6455883490d3244c43448eb927223aa277c72f09dd447e2808576a23b14042ca8576a23701ec05f87a2a23302fc286813ea22f00e404051158e5e1cac2bc51138e5e1cac2b951118696)) (q (ReplayFast.packedGroup 6 0x4b5a1adc3fd175e303430f8fe0867b0cf41f340fd86360c2c09140f983b61e543c387150f221c5c29e852b023a1b641a090f120aa0c6c07d80fd01f20f9c09f80eb06b6013415b8f530936107c6f7449b882a126c24485aa9ea735d49a18d009bdf3d4c6f7934384ce2cfa9a0d0df02394cfe0ed8f06a67b2ecc78a4f659eaa12745d98f64a27344e40a1533b88c6102a99cc05301d200bc109533780c2204a99ac18902314cce1368084a663118c201532f8f221e1c7f4528f9eba17247a34dd98f2e1e542ed47338df61cca3e0c56907921f025ecc46b02d2022a5eac4ef251e13b25a1d1791683015c2054b3f96822cfc1b18b4297a309e49694bcf8172010498d81369793099c1308dd886d70dac5ec8bcf06c62f521b5cbc917a20dac5e54bc986ce0dc45e4532da65a3e5c2148f68a65b107c2118f72a6573e0c7d2841f1b454ca672381891d894c9e0228080a64b11d404c5323a646109c2168c32a647310c990c4291945307e60f8f671af524e680a901708fe24e298fc6b125a54c762f68418a63721744188084a633016c04a5317843a309298ac47501354c4e033847b01393d9e21584251ecd2c3e58a8b110c822c3a5c5c6091715180e30186190c3a2ee2225c45508964c46396872b0d1d4c3e210841d1ee54c360378416a617014c071530988463682983d307261210946c953099f2e4c1e210842d1b0d4c1605c91f7a3ee436680990d8983f109c2108f6897672ecc60f861d0c1e2ed260fcbb31776185c60f4bb38c32187c3098bb2a607121c35b849ea60312b420452ff8c4611cc44b51a780b6469c41544098c9616f420450d38f66434a97ec92f01054bee49b8132a5f313e409952f7a1f64bd681f8520a5e713e4291454d89ea11c446445478a8e110c2a652f18af606fa977c14d0f454bb627c90d6a5d7218447952e9a1d21262973c62504b54b96022807e8c770fac02284b700fe20ac4178831112e22f481e863b07fd210e08480b901a2210c80b9015249d147e27c851e8cd7246c10646638cc61114335441b8836107c6c952e3845a17ca970c50d0281089e01a9107044e0c8249ac6fb0e6624d445a8ffaa107420c1eb475381e206dc08947518ea21d4c22d52df802e009410a52dd87e6118c22d504d901e2034385904ca5b7010c2e290f6a5b31d3c3fa8798a5af1bf439a506b8e960d421dcc3b906b5075e0eb838d07cd1cde3f983c70d1241aa11ac7210e661cdc08986cb046a224a876c39921d94b5607880cd021d0eb61d690a58fbe0cbc39990a507a94b4e3158666a5a3118424f512989ea44a2967c501091e116a966c04304e20202802c7b320094b2e13b808aa593406493652c78c424b163b18666a1df1134877857307921ef2961c8771119499e933910ea40f481c09f52c188aa199295fc14d0a0e151295ec4550a894aee2ca91a8a57301340b2808aa307133c8c152b7829e443a95ac3492567141c0a151a9891e46a2958c4f90a414abe41692ad84d6020a28fc43d207a147a955c147032a443a8f8c66b0cca1d448f851c984c607848e452a98c5e18b426484c30de54a9e80c91b8a54b078400a48d990822362487c265121d16e605c85b8a54705e404b490f8d5218942e2864b253621ce439890ea543098c41b529f8472098c806529d8f16150a94dc1e103f94a662488574a52f00e487b529589f22322949c5950a914a4623f8181013549de1fa9276a51f122420b528da02e49f2945c50d035d4a263158694a003067c80040a1889602848875171a2e2226291cc28b24714a1e1ac875d08b54a1608280e8876316f444240d9806a036410a429587620a528efc47923bd4a0e2d986f2a503142c28492568097012c2e483fea4ff189444b527d80ce11ec04b527b8c4a232293cc55309ba105293bc48b227949d63128256a4e7050c902813ea4e3003c12b526f8ed61634293526d8526407a935c5490a8a1c543a886f2a4d302e4919475b8eb60f0c3de52678782050a932c2932062462a931c177037d498625184d4a4bf177c31a525d852640ca92dc1810b02489292cc5110a1e495e2e685d30de5495681e843ca4a746bc90b884111e5494648a883ea49f016c90e51a382f204622dcc3ed00ce05e400a91a2845308a42dc81eaa49b040c278524b905a43ea924c17b2219491e38985dca48b11f444b484b909623ca921c4c523e549060d181a5064146be2c091aea47f054c91ec0bf028547fe075819923fd48ee22d81430eba0d6291cc177014548de06084e7095548d641790f29147228c36a523382f613ec099406b8c4e095a034c06900d60c82901c4652405482e05f920b221d233e27e84ff097e237c4675231a3e6116a905c143033a482a917c4f902f204cc42bc857037d48b627c8179234a04ca915d13b205d239e312826b04b64084041489b9136239a914d011013547ee1fa91faa44f05dc04b5225a42e488e0df922190d220f27fec1531ff9487e0388320a42f11fc90b521d82f2486e8918096a43302e406852178302025a90ac06708f605e4909c0972423406403f520f88d21e44266854aa41b18ac817c07b205d482e45b854aa41305e404a52078a96050c902c3c1116d480e2eb91b2a403175c86f51ff8672048a8fec46d050a013c04551fb8c5645ba8fcc8c322e9212603f88491061248e0c48922a3ef) (ReplayFast.packedGroup 6 0x30360e7897e981724e474e9015202e099c73e8c071d3613e409b824f0492225c604c00d0131301e22b84470b2e05848684c0580f601dc03c8e0b1b7a3854601c041017221240674bfd84d602125fdc9ad133e1be44c689b113120ea4852451d932614744d84bed8fe242da3dac7b5032e15da5d7cbaf0aa52f862bd857697bf05a41404bdb82ae022a3cac7950de5017e05d80f10265017602e805e97af11fc99a4281809e0a025e9c58b09310a06140808a907f20fc04c4bcd8696189c89b4bcba296148a0bec06302fa025a5e4cde904ce3d3241fc83f122a1a0a012c0250bca105a5e1c5b30be12ebe47e8841012d2eb613191e7204246025d5c4f902f204d25bdc437002210e45bd834b10bf217c5cec81b04b52dee1a5813696f30ddc3f2837a8323030c0c8813e96ef0cdc1794b7585d608325b9c15120012dc681f808296db17542e786f296d74ba487d4b678afa2d96238849896c7110c9604b5b8ee6188c885417f82fe04625abc4730d3e12625a5c07b0a220d5489c4b4588ba3d3a44cc9430f5510f63128269069610f444c885d103604dc00792e6964b18941a591369643160427a8216963f11742014b1d89ea23d480b8581242e060402c9278962f10d4138864a9183230487a864895df040c2764aeb8a462b8e8d688f28957031425546bd88c2166435e849e955b4bd404247538e2a13522cfd0cd00fd15063c68662898314042ca929c897b4bd40414295852a096a17fc4c10d9212f208ac33100e61d4a07bc0f71199043608a82ff02190c96037921e85cb119c20240f9927220aa01bc7910f2a3d7438987150f221c5c99780f9006e4cc47c18da3085210ac2a08f15079e3ee4998845f05ca127c241932a85cb02bc15f82c5058e00747038f4505be09b45e540378e261e441728325006e1e442a0c0b11f710cf65af8b6906c62d5a16ec051081500de3c882dd006e3a840b28e00806f1c4c3c8803705cb3a8486f8f82806f1e449978037067a0b9416e87950f224cbc7ae8f0701520414972883110d20f3c0de8ea11cb2054c0bc8ed480bf017c449433d98063c1a172c2dd0f2a1c4c38a87910e2e4cbc7ae876305ca3a8457782b726710b96972883311523c1c79f83cf04da0de47508153010f0d2c76a40378f221e547ae870b0f2a1c4c38a87910e2e4cbc07c82dd0a8200dc17286f5010e0cf415d82b7054a2ff46058c07175a2fb4193859e867b1c2c3ca87130e2a1e4438b932f01f20b742a0803705ca1bd40438763067a2ab458b8ae304da39e400e82c1058a3aa46058c070c1a3022571cdc502ae029457580af1cd2383c571847502f2046491081c0962f05945e48aef80a6457410a4aad97ae2f345ef8bdb055e0b041938bc3173a167e10e861503ea0ee611d8aad0e690cf673890df02ca3bc46e892e5106622a41338bd706fa2f6c160801d173a07d477142e5879e39c40b281531ba20cf413382e4867b0adc2cf42e587962f345ef8be106c623bc5e9408796422c9458e8087163e1fa41b78b23057e2c32043c32905760abc1608b0d162e2bec0f8821d0c2a2fea01bc10505ca021c0ab81531ce237141e781c310ce20b49728e891682102c73c80372665021e19e8105010e05ac86f8de905ca3bc41e781c310ce20b403f80391b05021e043816526763a2219ec10505ca0ee419e81c310ce20b49728aef15c62cc60578e0095df10a47008aeb82ca34a2571ce9702ca37da1dcc3cf067b353c2158f1485cb3ba473f90df02ca054c7a68ddf1d6e4b944188869037e05e471b80a915dd0b7607c932f0e2e1e4438a87130f0e1e5428a8ae317561514280850715d6437c19e82dd1dd23d8c2c38b7485bb1c5c3858b7505ba2d6c3f587e716aa0b1c5ac42dd8e2a1c4c38582dd05ca1fb43f5836f171e0afc5a542e58e161c4c59886d90dea0b945b882bb07722d2c1b48b6285cb0ca43e887e705ca2ebc30a85fb168a2dcc5b78b6d0d0e42ca5a2c2c705822ce216ec2dd16632e243f587e716d60b1c5c342dd85ba1bd436e81f50b8e07dc5a28ff316612d165a582b716752cc63f587e70e6a24ac46e8b3116ce2d9415d8b4496cf128425f4b3196622d9c1618b7896eb1c5c38a87130e161bd436e8b8116f62dd45ab83291fe62ddc25084bf11c22374410892b05ca171c96b433d9e9a3bc47c88ebf079e161c0bd8b69165e0eec19e4bab8f2a1c4c3c88717265e03e422f846317563d347788f7b079e163c5ab8b6905760b0400e8b47166607c47944bab8f2a1c543c88717265e2b8c235845f15de3c1c6028867105a4b945d54c05879e04140e18c038b1e3ee25fdc23b25860b925d5cd01085237da577cd7508523d52575ce711cfe0f3c28085071d4e39a42c3817b16d22cbc1dd81ab061e0f9a571c0e71d41167e15f933c81f31c5438b80f90a764cbc3c887130f2a1c2c571859f08063ee41928f8295d30fd48b74ae38a7a2b8a573c2df15d12b8e0738ea11e0e2eac5798f5d15d20ca457783cf05be2bac15782c115ce2b8c30a821d25ae2ab411d4bab8212368a07cc7910e26076c9a080f91f050d6e036848d082903e63c880f9064b10a46d140f981f21c2c3ca87130f224cbc99f8325079e3d92192c7950f0e076c37a870b0e261c543c8871701fa0cf407c811d01920d6c5fd8c03180a2eac19281f50c2e0b945d7c8891256))) (q (q (ReplayFast.packedGroup 6 0x16c28e8892843f07b438b82f506760bec3b1812101ba0b6c22c8019089e00a48c588a71ebe3d6434a87b70f661e747b088550a7a14dc072412185b61164223807b00f238540908c711c5a0784021821f1c660d2c45380850ec620cc438881b03fe4b9c2de8e590cd20d3e15f8660843f01e46388e2d0086078409080dd05b602146e28833105620bc438901503f207fc10f8e0b069e03844a8807900e634421a7c5bd01ba11642238019005201e4072840b072a38ec33485c91cb1087e2de884700f20784635807b1c2a319c16d8447003202e406a80cf095a1c141988c7908160d341a78e3b07d612cc2e08817123a03cc10f88149b8b0e641cb897e98f301e403d8e1508ae111c8978e5318ea25fc1cb854a98eb0e541c28a06914f0d2c042837b114e20c2638c0791a2200e4090807b1c2a037416d8c751c160bac719834b010a20cc415881b115240541bb837b0ec631c40588e21079e39743618c791cb24b9c3b9800f1ca604c42ce81b50372259263cc459088e09e43334c7580f2344401c807b1c2a02e4042882f108e033c0848e21016231c603c8bed9c9234444d1c42d1cad048603c80dd08b2111c12f826704d6098c7198e591c5a0bac72b8e0b1a22268c05881211c42199c084839912a1268e03c8d11085a392249ac399124b42c44d6451d81e2017c1d6c433012d0dfe22c844700ee0cdc102828905ea0ae438d87170cc1076635a8f5f038f4a9c879411786fe423206ec11701b903fe22c844701bf1afc3c6866681bb31c403b8dcd00f6372403c8dbd075a37c407f80dd01be0ce422b8447089e264c0e381d903b625dc4c68545133206246fd85891bfa14742bb8bed135a0cbc49a411781fe31c406e82d308ae113c03c892518ea098c1338d75038e07640ed8977131a266460591150aee22444c4824913060aac15983c712f6269c08b832b0fda08641168ffb134622c43028875047531d61d6807700f202cc49280ff01ba037c22b844700f2076c2a2899918ea31e428e8e5298eb0eb449280ff01ba071c4bb897f03b62664152898308ae037c2238545129631d404984f90a3a020c832882b1312094c44b4925875a03fc06f844700f600647638d37085224926c1c26304ce3ac41758eb49aeb3b9c1758ee098eb3ecc6ce8447003210a42028f7c98e30eb403b81b300f202ca606c98308b201ec22780791c2a0a4c1248ed712fe0afc34a43ad86720eb407d8123038e0eb607f80dd00ee01e460683ad18ea0eb40588c0d18e203fc06e833900f204ac4bb811f0b2616647298e5d18f226c43b78e3305de0bac85c8e2d135a098c3ef8d8298f303fc06e807920ca26241a58e3305d60e5c63c8e2c8ed3098c4dd43ad816201dc6e68c0d18e203fc06e833900f225dc08f85930b323c047858d7513621dbc3b48ee705de0bac85c8ee1135a098c1d68d8392fe0e2c4c64d7580ee373407f80dd1ae931c607f80dd01be115c22380770a8a31c46e68f01133214746bad06513120d2c77382eb072e3b8463cc26312fd31d60958dbc98e3115c2238545089e01e4095899912ee394c0dc858d0a3a047c4c68c711cb9303605880ff01ba037c22b844700f6113c7558c0d0a8a3b3c4cc89770b0206e42c6851d1da2263476c8c718fee15da606c07900f6385403b8dc901623aac07f80dd181a3ad4133897712fe060476885991db20aec1e7898c981b01ec03b8dc901fe037406f82db088e00641758eb103c2010c131899300fe20cc20288711d760ff40ff4c0b84c6099c60582eb1c6606247ac4c0b9c5a062479d4c0584c63ce2601c82900e92c964c4898314b30efc82e40ff823a02c407f412b82f225da090c07904d61b0472c411f823e38840bd8e54823f06240bc8f0281ff0ce403d807701fe372408f812105ee377436c834b06ba073c4c4412186c2047c0d980ff05b60414602833907ba04840958a59070609d41ca82f90e221c6c5fd4a598256073c03b807b1b92115c22783a3038e076c44889770aee0bce0c48dfc82571c5c8769065072e4392090c11f05b60414602807701fe01ec6e48dc301720ce422b844f051647dc6fe81c703b604842ba411f80ee01ec07f8dc905b60414602833908b2111c08f8dcd01f605e44bb816b07320e141ca89cf1376438c15989cb0cce191470040ff85b60414602833908b2115c223807b089e04ac7338ec7008211d403f882b105e20c44169017108e21a446a80cf01ae002404b809902ee0a4c76b82f3023e3aac07f92171da243842bc857b0f66070c24c85ad1db20f3c34c86ab1d6a3b5413e88cf8f2e199a179c4ad00f631e4733833905a6115c22388cf05ee0bcc36e86d90e2e2d0c75d84b71d9e152c0e88542919f12b403d8e67088e00644678ecf096e24962028eba919f076c845412b85b60414601812b21e63482095c2db020a30146018e8f08ea0ce44159017124a233c00780090022025c04c81290256239c44b8ea1049635d2492c82b12723a744188869020a00b40158019089e047c73680ff124a05e497848cf85b604146028c03105624e474e88351d1e11d419c844718163a84312826b181a233c1cb8395129643ac46884f91d35233e80a8c7518e201ec17b8e7d0dea1b6438e834b164a0d7452c88e7026e07944674c0b85b604146028c031d1e11d419c8c0b1aeb303413c827d05e5) (ReplayFast.packedGroup 6 0x5b427e820f1426150c0dd84ad01aa39b2107d0a90ac628a45088723113613920c7c0f312720cb403d8c8d060a224c183884d11ca044c2718179037628444dd8563142504a61c68a0b18ea253c06e89590242116403d8079102e02e409489bb012a025c0e281a913a20a2c23a8481031e0bac1778f411e5e247c35d86af1e85063e03d80771d1e39b40b685930376284a05bc2cd06c2048403d8c7706a23ac445082eb1cce018c40b80b7112a0a3480e406380c6019444a417380be25fc06e8959010a048416d807b00ee01e40b9816b02e20384507820f031e3ad47558291079e06d40dd8ed91376284c2ca81a8852301ec755883110d220cc454812105b6115c223807700f20df43b185430af607040c08ed10b2602ca0c7c085105603cc0c7420f86620cb44e982c1141503ce80a901701e5063e04288331036083c03d897f00ee05c428a816b0192253c4159015202e116403c818f021e04440bc9319237204644dd80b3051610cc0d489d1026a164c1a58a131ebe06ec48f8a0b07760f9a107c291069a09520c7c84f11ba2134042882b202a405c417818f0d8e1b2c3808893114e0a3403292091dcd063e25f86d10d9a1b3c36980bd041e019440b417380be25fc4a780dd12b2021409081b303a607540e28a0b142626ec489832d01e205cc3f2818f06f6044c40f88b307ad0dee196882f00b6205c05c907f07ad063e3b1882b202e20cc40d844700f63ad469b8ed906ce46e49738ed7263e3b520b9c0dd12b203c419681b3129e20bc09082db00f628948328a07059a05cc63b8d3705d20a3444a8c2510c602c40c785831d8d0ba641590171066206c80d4173859a03c44538129192e205c02d84b280bf0aec0b9827d06f60dfc4bd80dd0242087c0b982e9131a254416d805f04f23c7202fc32d010a20ac80a883310360d2c453898904b6095444890db087626d4095813700be1c8c3e682d1262d0dee0b9821f010a20cc40d82db072a0dec17482791e3a17041a588a7057e096c3b190ab0c4e3d0c7a087b3101112ce0898065204d0ba603d82e886f720ac090807b04f20c1675889391e750ba613c8eb082e7021441988a9103620ac09082db08b201dc22784b305120dfc10582bb054a0afc174869502e61d3c3b187170f361ecc18292e706f63d72182c12100f62464769893906963d62178c34b1d5508fe03d8079038a06a20b9c44f08b2048404288331036087c11f82e90d2a0bc406e8457088e01ec03b8173060a06cc0b580e10a8642a44af808712ce27243d68a8892cf259c4b5864112e127260d990a9158a06d44e586411391257e52a895f036a2702182c21f010a20bc42388331036048416d89ed060a29a412a8a5514c2277452f828d05221f8c308892893db115c223807b1d5607540ae85430e3a0bdc19d90ab10223b62182c457088e0d2c77381d502ba150c73e84ad01720352174c07b05d2021c93a82931ebe0d2c76b42e9a5ce0ba412d42f188b2113c1a4889125ce096c34a82e98c4e3f9a0b9c12101ba01ec03b817102e606cc0ea80c905d20bc43578919060a0d2444892e7101a3fa248cc51d17650c1618289fb151228f4861828d12510c1648c87ad0656430c1eb892911620c1410e8851021e256a3d6ca7b14aa1eb454049298656420c11d491993ba27cc4f687ad8c82021a357c7c5217242aa28ec33b0e8108fe09080dd12a226344bd899f1306269c196821d0c2208ec43c8875123222c4357823e81e703cc28e423f936241944c482cd0e2e25ec4cf8983075603744a8832d010a20ac09082db0f5a229c64b83d3047e227e3e291d88f5b25ec4cf89a70c221dde03d8ed2810f01ec0438f5c8d5f1f8c32082930d5d12ce10f8085105604846e2838b072a263425989b08df320cc40d92748967116403d844f04ea0a9415f8eb11306269c49c82930fc63cec7a091331e85087e0428833103621c4415812105b6116403d844f03fe087c6e284b307160e544c689b10df2479c13e8ed51fce0a9415f89390d2a269c7ed87e30f663fa237cc641057e269a259c0851066206c09091e705b60214419887103f207fc10f897f1b8a289406e8959071a282c63a83a90e920d8409084b30df22882259c61509651be616d8085106621c40fc81ff043e25fc6e28a2501ba256419886f9071a282c63a83a9129e0d842de81ed1056405480b881b105e04842238019067642e417c87c5019203842058777115e0f4a3bbc749059a1bfc44f88fb06a21dd42e492750b7e327c146820e89671bfc198882b0e621cd485284b3125206cc0bc81bb127224fc4dd8a130f5a42a451446f9871a282c63a83a90e921bfc1b0807b00ee1c441778a210c2a1cd485287df125606cc47d816d0a2a1dda10fc085106621c416d81ff0b7a07e40f68459088e01ec00c821f0b82288430a84b30df21b6438e871706ba102c3348a0706964a3a37cc1ed00f60bd4185905d140e0d2c7ad45c186761c4417a44b380f6288430a8ed2843f0214419887105b607fc2de81f903da1164223807b00ee0a2415f86610e2e0bd419d821f1da6184430a8aca843f07b422c80770512111c042883310e20b6c0ff85bd057e198415282bb1056206c0908939043d083e107805b00c6409c088420f902e147405e820e847f405480b89511306269c4d6821d0c221be439a823f1252)) (q (ReplayFast.packedGroup 6 0x12b405883dd05560b1460380ff1e5e26340ee8983134e3ce47a184750af6092c3f1851e81e70484089809112ee062411a808f12f625fc079805b007209ac0ec84470032072c4cf8407049a0a34269821f1326063c1fe8e82851b115c2278597211615d438e9066849b116422381d31fb5087e22c84471fa6074e1628664831f093487d409183b208d4047812100f6074c0b0815b031e34dc6ce8d2109f243ec020882b06064054079824d225e4bb44a68091049e225a0c7c1d902b605841cc81d303aa08d4089808f024201ec01c805b051a399c87d882b105e405c41491b900ea3b5c1828ed504d6087c4dd8a131416063c180430588b2111c03d8669263e072c83a8ed8851b00e4090830300fe098c135805b0072111c415901723720c141268fd51fa60a3479c43059d4639dc750828d8d6a2f42126c82b202a405c41780b9225e09341248817086202620ecc235011e07644bd825112fd076611a8113011e04840ea81d3051a0762181c0dd12b2043c505428d84a2282c50989bb01ba2564090845700f6113c489818f051a0c0469b81890696367c50388910aed0c0619680f100f600e4032810f059e078c63b8893115a3fea146c07b1ada0a3475a425188b2111c135826304ce0b147ae90bd1e3907660ea89d313d202c413582671ada3d547ae81d9092e27ca11ac113011e06cc06e823506fe25ec4ab89b903aa074c0788250851b00e4087425186fe0a944eb8121051a0afc06e895713c20cb44f48447089e27cc24f8307092e32e465e8c24846b023c1ca82b712f5072e19b871b04120be208ac041021d044e04781c512f60adc0e281cd011e25ec0e5897f04d6099c1628999088e113c24f8307134e125c7de8fb901fe3d52079c459088e09ac1318da31ab60b1485e408f81ba00ac00c8233016203cc12883cb011e07140e6895112fe26640398d9304d6098c24b8da31ab6269c35f82110cd6369c32c81ac811f094419580dd046a03cc0d9808f12a225fc4bb807301e2044c1339080811f094419583cb01ba02c411a80f3036604840ea808f060e0f5c45888b311fe214408a8965138e01cc0788112822b21441818115060218744e5430380f625ac4aa84971d8e06242c8430190ea214403981150ed20902047c0dd0566075412883cb046a03cc0d98121060625244ac895b12aa2594180821d011e0c141a687eb20e625bc38b889e869b0cac1eb88b1116623fc1a6889503161644216826312510d36391872119d225d43fc896e860b00e416782d1102e48d2181c2b306560f2c0398c3f18760c044dd8a13140203c40c79316860309ac13182671b46356c6b686bf05da0e6439d830284a308cc00c80dd01e600ac1288301141626344b081d500e609ac13182671b46356c6b680ff073219ac181c1ad1b4d0c060d981d3055e0b1c4a889a712ee260c30e80f100e641ba11ac30504a208d40e982af12ee0edc4c14235860a0c0c18081b3046a0acc54089610c3a01cc83d430592260ea41d781c5136a22444c4421f92fe074c0e28913141503ce10f80f305760a9411ac23512260eac0e28982846b09444e183b7145d087e3e282bb057e0c1c0ea820f931a269c3f4891b135903ce12f81b301ba0aec15282bf01e625ac5408a35046a0874105820f0c2e2ada10dc33106562582079c2a50576097c0d980dd0c3a087c107821b043a01944ad803901e5083e1078928843f0aec06e896104be06cc15d82a500e603ce198812100f634dc041882b01e6044c83d83050436010c10f4235866206cc4d38a81038a0e541eb89cb0b8222c445680f1159624b44288234860f1f1448d8854860b214c40f8877116608ec1eb90b485df43a40414291801600040324251838a072c4c6420f8086078410f4129945e074c4c1410f80ca078c16d812100ca02144159017202a002c00780b7030e083c087832d01e605e40bb8939059e115c0b9812905de1204148889511620942148ccd3052233a2094c2db02420194042882b202e4054005800f016e061c107810f06920f2c0bc87c5025207841a58c8d192e082c17382ed1b8a0e5485c8bfa825301941678121010a20ac80b90150016003c05b817901e6061c16d820f021e0cb409442238e221472087c32d010a20ac0799017202a002c00780b7030e05e40bb8939059e20bc4238833115204dc21984f909fe13f404c822305de0c1444a8893102a22c4426810f01aa0b3c0f2891d07a21c04453430588ae113c6698c81199e07842cb8c8d0aee09d44488c9716f2296a177c09908ae30946698c8119d20a4c148c78919c5083e03280851056048449c9015001e078c19680f3059e083c50381371122419427f8a29144a1c8c3e688951131083e4bf832d0242021441580f3202e4054032800b001e02dc0bc8939059e05cc0ea8a13031e083c128c34b07a9083e00588b311fe16441289324831f1f143f287eb144a288438b91d882e70cb46408129912a22c41a583d0816f0eb40994065810a20bc423882b202a405c419881b0242037416d807b00f2087c02f8959129e25fc0b983611b8a0e3463a8a2514160b341d48749065a02dc49c80f30252002402d806700ca063c17382eb05da0a440d981791376083c0d4429194160cb4089884d103e224c459872107aa2484510420f865a25fc22b844700f601dc0bb81c50266) (ReplayFast.packedGroup 6 0xcc4399851d135903be03d80790352153c4d883cb074622441e089b5034e0d7c1d787470f5603bc08185df1286265c4c988e31199043e04380dd00be254412f838b131a043c001804104363a6c10fd2f9219a020a10dc25f01ba017c4a8838b131a043c0218361010e023c00c802905d603946ba8f39095a06ec27c84bc83a7037402f895103a6097c1c5898d021e011402080431d060bac79241d380be044c0478459088e25fc0e98f87022209ac3338f8283a7017c4bf81130242037400c802925ca20ac80b901503a6039410580b9224604c4124809a83a74b9441788bd008a017c4bf89b1010e023c0908459088e008422784ad0e3a0ffc26885bd0c8e128c3348415049648547d2408781ba017c4a88113011e048422c8457088e01ec03c808712fe0a340e982f112ee06a41828f8704d601149728fe9105e1e5c33488bd0a9616f425683fe83a725fc22b844700f601e418081d30a9226c4972821b105625dc49c81a913a2436c10f856321522624873822113190a3602f808712fe044c047812101ba115c2238079051a0c1c18085490a96086c38e897713a20bda183c97f08b2111c03d807905e225dc0d4830504c609ac7a18fe90f2e4372182c457088e1e3c94942f188ae111c03d8079016e086c3c78548841709ac105428d803200a4893420b9d4a03fc75041d39e8e3bb4095834b21b62622043c25f01ba017c4a8801900520aec4c6810f007201140208d21224e35f202fc113011e01ec043805f0072010c6a48d3703a603741ca82bf00f601dc0b885c105123c747a1878b05760d2c1268809112242a44af41d380f6021c0478077072a05c40b5805f0072011469b80050416437c7a3834b04f2239c7c1405f810e097c148807b011e01dc1ca81710226048406e82db00be0214007882b202e40540488177016e0aec0e98595049a29dc3b18eab114e3b9a0e9c07b00f2047c75592171da102de78581791db1024622c807b012e025405b847508fe12041458ed91d8e3b4448f8ed6810f044c047807700f2021c048811104d63fa436080b2822301dc03c86c30165043613586bf1eb902460438113011e048406e82db00f601dc03c895901220d840b8810d0222281c1468a0b03a60d9c0d48a250b2a0bc4509428d9002201412641d3889e282c0e98367223a1fcc512411181ba113c448811721b644740e9410d86c201ec7858ed9060605e450390db13750246089808f02420244182828d1ec20e34088810c860b01ec1c28ee71d6a436c0bc89ba851b0244043808f051a04341c6824c851b20140884091810e044c0479065073202447b088010219021e089808f01ba0b6c03d807700f2021c1469065073205c418089591426281c1788f611dce04340db87f71376431c0d442f180f601dc0b883010ec6020c41988a906fa06ec178430380f60d2c76c430184ce3d843c5826b1eb90a36043808f049a0d841c68385021a023c06e8459088e199c1258a7713a2044c131826b1e7e3fa4176874110210436089808f01ba01ec4ac8a131416281c19681bb07523aac1ea8303116200e402088510219093622b844700f601dc0b5817101c2150a125c26b1e0d021e047812101ba1164223807b0122199c0438361071a0e14088824b047e098c1358f3f1e0e3b547ed82eb12be3a841249304849709ac089808f00f601dc7f482630b2a3cfc175816c84430ea419683d3115a24fc11a8a9d15be03d411042358e961eaa110c8af11f622b449f88b111c61d243d5826b153a1dd436484de8223044c04780dd00f601e44ac8a251416281c19683a90e9204444dd81a92152153c51487ab02e7251445a83d28223282c06e8959065a044c047807b01e206d475583d5060622c401c804110a20442043c459088e023c04886670226048403d807700f205c40b98335022e087c04389bb04363b64755859503b30604768408780f2076410d8086843f01ec03c81a9077616541f3421b823e05e42ca8f0a810f272c4e789c10c8a021a0b9c07b011e01dc0b88459088e024433380dd00f205cc2ca823f03a6076408f89c31396273c1b981dd8c8a3d720ecc07b04ce3ad20e9c07b00f225644dd8a0b023e06d47554173822601ec7b08ed91fd2099c181834b000a239a048c07b00ee0242089c08f00f601dc3e2891b022605cc18390ab124a02461cc809082e7023c07981130f8a246c0b981ad1562419439b81d903a6288451c824914c907665058a55049228ba0e9c7eb142628c41248a5a82e7023c06e80f302261f1448d849d056616b407b90650a7a439207bc7c5093a16b42d582b3058a01ec5468891215215844e6818f0a7203dc4fb8a85147225bc5328913043a27140da817281ef1f1424e85ab0ac242a4448854f05660b1403d8721214e03dc48987df12e229a411081b1158a05ce16681731d5503de10d896114aa28bc53a8a71138a0b341d9821d113603da0c7d0af1359044e3e2891b066a044c1c6838f135a0b1c54d41138f8a0f9c16383bd1202044c0c7907d15ae2b3c3e78ade831f42ec4d34113a13a4282079c2bb057e1f1448d807b00ee0c1c8558397124a024629e8170811f023c22c844700f608d4048897b12fe09ac0798d831daa072c0e940f3846a02444bf826304d6044c4bb808f12f6252c0ec812101ba0064014807901e60bac0728c0b1e7e)))) (q (q (q (ReplayFast.packedGroup 6 0x3de821901504b2095421d800f026d03763e2807700be01ec6e4806506960d8403180791b7a315462c80dd01ee044408782a50756061c089411180ca0d8403b805f00f637241a580791b7a05e408882a5022728b486d89be822301dc02f807b1b9201941a580f300f236f422c844f05160a4c70186b90d2a22443d9823f1381043e032836101ba01dc02f8c5918aa01e46de807b1b92018c1a587c501ee03cc22c844f1b9a0a9408782931c061ae434a81c511221ecc17989c0821f256c087832d128a22d41eb410f80f628b4448835d21b629043a289bf03121eaa07bc07b12b2281c196905d21b60efc4dd811114010196079806300be01dc6ee83951b8a0e3463a8a2514160ea407b80650446288207bc0dd00c603cc03b805f1bba0e544ac838d14160cb463a83a900f6372403c8dbd036605e40dd89bb142606a4854854f145203dc09040f380c601dc03d805f1b9201e46de8c5518b203744bf8951021e26c40898ddd07160e0c4c68989065a0ea408a81b302f206ec4bb8999035242a4079854f136a04860b98234822b03744a8806312fe01dc02f8c5918aa01e46de807b1b92043c4d881131bba0e2c4c6838313120ea403282231359044e03d836106960dfc4c4897b1122045c82e90db066226d44c683bf12ee1f344c1811182f20614554410f80c601dc03d805f1b9241946e2898906963772086c2bb140d03de3e2891b218103be24092292315018e077806300ee017c086825f00f236f415982c701ee26c44c183a3131a0a4c4488e03136a1ae43e68e0481ef01dc02f81111c02018c16282b3021a09946eb82ed00f236f407b8e050d72380c6ff851d0526275c30f8a3881ef018c16380ef01ba1f1448d81ad03aa03da077c063021a41941cc898904920acc4c1406380be01dc08680ef00c6381448d810f00c6246c02f80771c0a0444700810d21560e3408a40638226043403b805f022238041ef87c50c4a0d8403d8dc901de370c05c80791b7a315462c80dd022a0e14090896b1502298419683a904920f4c45888ad00c624fc8fb8dfd046a2b4c3d98e03090220fa090c10d00ee017c0888e01022604541c283df0f8a0d8403d8dc901de370c05c80791b7a315462c80dd0c8a2a244b88a69065a0ea412483d3147a22c4456893f23ee37f411a8adf0f660f1c0d8829f0432225208ac9a70c8a26c2089c10d00ee017c0888e0107be1f141b0807b1b9203bc6e180b900f236f406e90650732269c4c4898d12a20ea4124832d07a622b4459893f11fe47dc6fe8235136a1ecc3fa8e0313321a7c0dd85908223043402f807704be01e46de80ff1c0a246c08886990d6a1b0470182930226045403b805f1c06189c03c8dbd052612046f8891b1c0a0e340d68a8d0af61e94341891511ae126208ac18f0562260a089c07700be043412f80ff02221ad4701862700f236f414984811bfe1a6448d807b1b9219641cc87971bf613e44a589ad133e17ec8b841119236017c03b8e05021a03bc12f8459088e199c087d0ad12690436077825f00ee01ec02f8dc908b2111c6ee8269069638046ff810d0cce199438b9065039614740878a60821b01dc02f807b1b9237741a580791b7a1ad47018293164a01dc03c805f1b7a1ad470182930d7e246c702807b02d60acc0ea812914721fac51840ef80ee017c0778e0102221b04086411180ee017c0778e0104be116422386670222377407f8399071e083c702411188b2111c12f807700be03bc700866720ca1c5c332807b1b9209841a58dd714c208246ff851d021f277430d8a6481df09a413280ee821b01dc02f80f59be203c66ff842d19f503be6eb82eb1bb902de2158cfa812310b46ff408f810221b40ff408784c609ac79f40658dee429202fc0dd00f6023c089805f12a2021c76c8eab00ca06d40db898d1332045c3fd8989055e3032032c07b0226021c76c805f12ee019412f80ef04d603fc76a4065822604841488065010620ac80b90150121021e02f8087016e03d4078817721b62624032821f06963d5a032c00f00060192078c0dd00be254405b80f512fe0dfc4bd83310226023c090807b12ee04ac0788c7d19023b9c1a58989022e41744c683bf262e260a07ac0b700be023c09080ef0256099c77340ef84be017c0898459088e436c4c480ef01ea26c4873810d04d6199c7ae40f58226017c86d898901de023c12f871701ea26341b2810d04a2269c7ad851d12f6186c4d640f580f601e40d48457089e427c40187f70ae503be1818f60816f021c06e805f12a2044c047812106c203bc83283971b8a0e3c4c4898d016e05dc07a878d1fae098c27c8f43221a0bac10540f580f601e40d4854f065a0ea412583d3037622b44cc893f215208d44da40b780f625dc09580b70f1a092a077c0dd00be2544089808f024201ec0778977025602dc07a825f0716086c4c681151cd903d602f808f08b2111c4bf81110cce092a077c08700be023c06e845700f60064227802900f205dc0d4810f12fe03bc17580e5095a301427c80f507460d2444883c1026a069c80a88e90a42040c2bd857281eb0bac089826307be3d0a077c05f02ee043c4bf81d300f601e404781a90a9e021c08982db0416010405c80ef131a427c4cb80f5095a212406a40f581ba254407a84470032264c20588cd0e36072c472897b1266) (ReplayFast.packedGroup 6 0x271630a8b8693871c4c2f143478ec641b2173c2e7068d26ee23989ba938311f440049178b2e140448b49bf936a4bac97649bb8c461a024dcc4dd02ee0ef24dac4f9133f12dc290499989f234da4cbc6230389264e0bd913f24d1260e0848e8e92f7188c23c8896924b1894134892492ef1d741ae49758bde10624b8c34b0fe525be25b8f0092cf3c043b98ee692cb040407580e50672414a4b0c1e90b75257e2be8d4a92b7188c32649598b2a150a3b0c7b70ec1255e23581650a9525560a7923c929f0e54109494d89f24bfa322c6250c89203e3d98595101d252e16982d70425252600192f8928b0c640d5493f82a2050a49ac1670a8924ce3128265233d10f627c843c925b16148804863891a218a494c03f021202e48e749258eda1932491c10100692486312929b10e6193a48ec2eb073d246600780d4922711ac5ed41a5853a06947ff490f89ea160425b919291ff2f4c89a88d28d07188c46a891116ae1a0c3d28be091f7055c472c5070a95154e0bd84fb0aa5233e05f81512615233628381408def143437b48b5a4d6116a2a3c1590a8d22ce3ff88af8852229e2138da0914b141c91f48a18b1a227e1e781c09137006c8eb489985a60b5c10a4895828a0b6406291f2912705d437b817090eb099c6bb486d8886115433348638e5a1cbc036841890a713e427a8d3890a315f42c48db0909f3c642c18f10909b15f42c48f1290931cb420c484384fa0f52035c1e100d520fe23491e2903f11a433084550a85113e21f844e902b099c6b948059a3e34d49348d94900711c4400c4fb112d1ffe7db842b1b251fee162801c8ff310ac7e247f789ea189c9224701848a1c023fac4f909ea3b223f9c4fb02f604d23dac3fd0a4d1eb616982d507491eae16c82d502851e262c2858f1fdd1dd6248819f054a028a3b4c4ad09791d2e05f815100a60bac07547498a2247523a3c58516c91d1622184550cd11cfe46a8b668e674ba403f4721803e00cc106470185ce007237bc0bf02891b4e21f844d0cd10bd638d82f48d9f1b6437385e08d9b0d7c1ce46cb8e5e040c19046c9873e04e41d346c788d21e5c0b090ea8d7b1c4c2f046af8b7a1d8c331469785d60072348d0e917a50ede21a83b68cf709cc5ad467186564c5a32cc043239116e623d85b88c8b099489240ef852603ba2e3c4fb12450c9e19392d48b2309c496d45738b361ed2295c01316f5147e21093088a3b00ec42143b5885a3d9a0ebc33503ad0ca6024917482570ca40954235876a08d207fc27d01fd13fe24286bc89fb122c98e44e586524b5a271c3b520d5137e0ca9176897f11ac95c438f88d62f7a094c38f025112ce3ff873e85cb014417242dd88ce0b72080c72f0201125e386873c889f113433342cd859a0b3c1ebc62704b50f5623488ce87a303ec0d743bf8f2e0cb21dec4f50aa50eee33d8556876f13d42be86710cf62d9c865855687671c6c2ed43af88c246d21d6caa30d1d0e5e2d98ff68717165c2a2438580a62dd21c1c04523f243ea1bfc58909310dee02890be86a30424067434d82a6446a1a2c59d093d0cc62829256865b141c0ac854a860f052c1a9819302790c160ca850d029604fa181c58109ea4bda180c34521710bbe1778bd285ef122422d42f38a56116a178c05b242d0b8e27a8522852307842e3929e851b0fdc8964255850a19a2128c1092431087e01e821e849b1c3c39d424b87e6130c294913c847f0fb427a8477112d08862de8402843f08e4487421b80aa101a10cc50d2555083e23f8b1c841711948e041d3830211fc2c084f5175d073e23f80968397013404541c589ea49120ddc6230d36192a0d8c181244906b634b844d0d21063e236808a830f1c1c1714185844620220b9c21d047504ae37e82e082530cd4090c71705e9045e03d8a58822b1d241a84113877e1a52087c70b207103ce0158019042a0adc10940299b4a03cc014857b021e3eec088c42d1fc5043e223844f057e127a079c0771c0603cc01c8085106621c4014857b00be111c0158019089e043c7a0820d058a3f8c24f842d1f75043e03b8e030072111c00c8fe3085608e47c2919d253503ce03b8e0300be00ac00c825f04c609ac7a08fe701e63692014c0771c06017c01580191b4a00a412f826304d63d047f380f3842a175c032cfe300c710ac7c2402980f2396c6d2805b00ee380c01c807b1dae0194784817900be00640148063010a3f544158831202e4054434924f012e06fc7518433020a038c09a8167222103768d390f280c701dc701807b1dae13e40328f09010612f441884ad10d2018a032c06500f2396c03d8ed703123f7403b8e0300be006401480f303aa076c2cb80e3130a25447ea8ea309f20372079c0791cb601ec76b81891fba05dc03b8e0300be115c22789990aee291c0e7889112ca296c1a5812d1ebe056c0b08ea31faa037606692f680cb43544cc81c5138d018e03d8ed700f2396c03b8e0300be00640148179221a06fc9428ea280bf01dc02f807b1b9201941a580f300c60374702891b021e04444489065151904465038a5514ca41c43e987eb0e2e29b452d853d2071043e03b805f00f63724032834b00c6045c08640dd80ee017c03d8dc900ca0d2c1b080f300c601e46de82db08b2113c06e8377114a03dc14582931c061ae434a889114aa0f943fb87fb0499)) (q (ReplayFast.packedGroup 6 0x1fa586ce7f0d3e1d1c6cf432b818e0cac5864ba185664022586c42d1d3d27a65ab88d5105a27a2572cb57097323544168bfc8657031c774832b012112c62c28dfc865700ec084806d091a218c34f84730cda01e487d8dbf106620bc4168915108e23545ab8747085a15ec4e684170bce26ec14590091fb2139c0cf856d1fa21b94769846325ba02e42db926b01a205ac25687830a85031e7478d931dd2188c6b8866d0076031c6578deb19563e7434d90fb0b2220ac795805715ca3e6433d8f5504ea2f0c1958f9b092212c425c80a31b8a0acc13590f917ce17fc5d044b9a1f620bc414803b0212016403a861721f112c680a8ec11e610cae87d8831207a21a44178847105220ac01d81090c4646bc2c081c505c612c425c81c307e200340088767104601d4067888706560b82572cf9d0d361e5679a8de8818f37c406381090f2a0474572900905660a947a28fb695cb04740cf816d1f6e1a6c57882bf04d62b923cad0fb106221a4084811d0b4a0a5c0df817720120a9458642979e323ed2063cdf100da12340848ee90cda01e487d883110d21e5428092dd018e06fc0bb9009052e105c518c5b70be5031e2468ee900f21e5428092dd0af628c406389cc946315ec036848d0c6e19b42bb87570c6a16dc20b40c79dd21e5427384e90a02042487d883110d220bc423806d091a218c01d807902ee067c2b881bd018e0f2c96e846307e6188c3368417004a1b942db80350be649ac02b830d02d61e0c2a184ad099203443a080b910163b2c7578a310b211e56336863700761e527a2c69b04d62c423cac06d091a0fcc03c89cd082e0094080803500ae3d14276830f063a040c12391bd0be6402436d828b05661d045d987949e8b1b7437684a30bba4cc279ac5bd21f13b060bb819f22463b02798c177033e44d47604f1f9f8616047e34b0d84d62c3278cc5811f653ba67718ee91e2b229c6be4f13884e349a774cee91dc63c462168f809dd310a4771c7ff1ee53b6679881c51e653b5e0bb836303793b3e05f834d02a647fc7fe4eb790562ff2754c42d1e093a9e2328da29cff4abc46a4bc3a09e2f0c2f282109cf3175c232821a9ce310946fa4e698696450a71bc4ad05c9383e20693069bef067c0514def8b7a09ac32543ff87fe20ba6f4c05722d5377e286819f253136fe2c58b6a9b671a7c3518db29a470bbc691481f8f16207a6b8cd71084636fa198c5030661374605c865892b314044ac4dc58556028a5f0c17b24d213ec5f04dbf9ae236c62128fb69b07458423185950a86203426187b10de535d635f85ac9ae3147c6c94d5397a63672674c3490289338e6aa84231e45334e2c786a50931325e1308c96999f02fc49f4c978696302a648c4f90e492c763b68b1c991b1dcc2934c798e2e0bea551d1f3154523f641a88fc98ef21cc32548038b7a4a6a337c4fb02f611f42cf807f002220ac41688f5100623542ab866f0e8d31d6131808098e3010c99945b58b6a18d436c85dc9887183c30e929a987f09941358dd2970f2e1c59c81f516b130ee50281f514313096374879a981b0b7c0674c0b83c20f5a603c2df03fd30166028dbf008e374a602c043008239ca047c2df011d2fee1348a748263457c09846bd87f2110422986670d7a19925f0c85911ee155a5efc2611bb90ffe45e83fe81f703ec8f74bdb84c6099c78f4bd184c632424b7c96f1cd92ebe07d81aa96f702e40984b7983ea3cf25bad02100d51e567e48f3517fa408449947838f061e523c4c58b0f112d962c68fbe96b74ba40404135826204d40078b258876096a58ec3cf06f1226e190889a96274a2c0a14321848a090c190493782f224dc97c422b87020512113c22704560c82554c26715512b5e1868ad69617099c7aa49dd82f2277256fc05b1e0a485c7ec4ad786160a7a1c5c27d0cc61e4c8f8415d8a0205741c54ad38ede44a22a0c27d0a812b3e22a854a93a3189c4e84ac58b26456255bc17925f12ac61c380ea9553098c6a94aa38f2e11a43344a9da022096254dc151221d274602289d0951b0b4c16b820c951305dc93e4a8582f229d2540c239253529ee1a688a5240a2392118c06d048617bc118402f80a60bac34b8385005e07a482b80ea94ef425c03f4a7586964b9c007813094e30f7c1644a6d8d363eda534c4f3028929963fb91c28e0309d438043b986660ee252fcd9f083e3e8220dc41b07f6296e9968d8694b33f942158da694ab40946d348c3a302230c1944a479fa210747cf4a4188563f4251eca3d148210746c34a419b4228f6215841f1f4528e623f889692b71dac4ad4a3584ea0b22518c69b0d3a3f2a517c023082928b63539040945331146218320944b188c34d864894431cac0d64a1385a60b541ce4a11a22e356a507c4f51ae1282e33d8fb2940f1a7431189fa9403246c10949fb8eda442a4adc69d12b51a5e13a869693ef2c2c3ef8b12813b05dc04e49eda54e445a4f4c26b222d278645780b10ffd27761a5918493af3ecc25b8e8e93a7188c34f864a93a31204497c2930ce324bc04043778ce20dda07bc34b01ee470a04ac28b02ee02524e7c45f0b3a4c0a4e6c06d08291c963b591548e471c8c392867e9397141c0ac8548919f0bac46748e582a62392171c58105c5151e3c785469393165c88f48cd829a23322cfc59f2465271e1fc81e90069) (ReplayFast.packedGroup 6 0x1a3c1d691569e9f1bb436d84d4980f09c434e8623180d3d36822824d22fd3d162658f3580aa456a798c26b125d3cae276831b06b13c6608181449e2b104c98691b6929f1a6c2f4862308f21a02344c94f04210f1e34483c70f793b8e38990930bc5230e2e188c29853378c1358f82982b309c6078c11984e30a23e4c7c9181e309c60847c98f9e1f5c3e48c1498531f8c6144c278fd21f4c6134c118f9e1f1c6084c278fbe309a5f2c3170de213b21ffc04507fe02125f1cbe30c0e2f9276cd24b10713b3e28381530a891a36346822d146123ce8d7925311e600048d641e78a22079a760d09921f52ac6558832c9cff055c13f8051011516863c585a09bdf16f416e4deb85ba0dec32f854a9adf224c97042f78a1a01ec1fa82f69ad7404412e4d6190b2405c49b49358b2624d20aec4cb02b9354e00b8071237a101a441c88311a134be1ef880c8b37166c8b94d238a12142c22a848f0f661ac498f86650d1e1e149414cf7a2921592676c2870f1a4c7a657c599260532ae2c985010f2e059c2a442e383820d9c1714c8f82aa0a02260c46909812d760bc927c96ab020c419883121ea40f48be864e9563059c05f8ab111492d4e3879260967f2cfc5ae8b5306ca2d525aec36f06d22d72642c05305d60852639c62d0b75301e3b5910a8acb0fcc23192ce8abb15942ae845a97cf11a43c5931e97a3013c96541cf80b6073a5e1c70f2171220e430888322a12dee036848d082d2dce2479132850b0b5c169804f050a08325a4cc8f23ce33b2456c62b08d24b3a02ec05d11592cbe16a82d304f62cba4cdc2d505a609f44cd4b2f87ba0e72586c42d18b91fce02b82830fe52b9602882850fe529b603b83f300a2441a532c27117a1296e0f08a0f808e301a31cc47502f2046480b88d3107223ac02d858b09f248b45e98523002218e446449c191a62d5a270c16709c126ee13c87f293371e341cf494d84ce19c2471c26713a12006946882a8fe70b5c16985d704291eb624a80b28e9b1d3461e47a9821231ca3a6c42d19b119be2658ccc89c31e5c3d643a988d247ea05ec26304ce321205dc4fb02f6161423880390cde167c00880bd017643cc4158831105a405447a880110d223543f985530aae1d340e0874707521f5c3d484231286238c270491d8536124c31586b50d2512e60ac84b88f570a1c0c74691817248b225cc5070f5510c60bd8b2e8673039419c80ea848b099c53240d988d247c43c88662818f35c406380d9048a10c46f6869f08e6188c52d84b921fa36248078bd31ad623544698b73105a34cc655807e8973296c34f84730d2243f47cf4431848a03640638d711bda1a7c31184311b161d1c46a882d097243f46c48bc30a9912e6218841b1af110c634f84730d2200e421890fd09723eaa218c42900721a7c25c8f6c848b091467d824501220362122c43100da0fd406c80c70cda01e42588055220e43f44dd899b11aa234c41692cd123a01fc041800704e627044a68d6f048a357248ec055123927061fa807900da01548838d2d048a34ba4ddd0fd0d3e11cc34888d7885a3f42258cf1508523c42218c0c701b226ec4e08dfd141610c450784b100da123446b8418941f282c2588b5711a623d423984dd0aa63722505c66d13d30154036848d07ea01e405f8025006910c602a84cb1d9e188c2588b5711a637242188dfc9383270467b842719fd26ee4dd8b0c939b283c6b749bb93d219b44dd8a0b11aa20b49668a6d00a6248e036848d07ea01e44e68025124529b66b084271aa9282e34f87471afe109c6d549bb885200e45728585085a3e3a46bc5e70d3e11cc3118b5711ae24544dd828b201205dc6e488ff1bf527a687e892d13d127062148de293371a7c2398d52927f16f48d0854281b303643fdcd711f2d036606c8d92848b09d4122469790564b92122c48d048600941c2424380da12344318243048a2dea218d0151382004491941e7817e0d5449f40d99be2031c3118ee300aa43f42188a6d14163d543fd899b007201fc41990f504d609d41fa807900da441c24688630c962d242de80d90d2e1c040f38b7ba48237123fdc7fb13373edc2c88f2e8ff700e403f883321ea1fea48ec06d07ea01e405f819f0dee00d41a481df11cd10c606380391dc643f402a806d091a0fd4311866d00f2169414b899b123a01fc34d8591106620ac87a901516f610c420c85e5006a02d45f38eaf24663cca5f3c27505d60e141cb8214886323d414b862309ba2f9c6578eaf1db23ccc2188552995f188c3fdc27505d637bc3fd4be78c462a9476c827504d62f725bdcf5502e209cc5bf82bf168d266e01c8bfd00da123433683f500f202fc01a85e50832188c4158fb70d36164414b85a50c46282c7aa815112ca266c83188cf1db1282e01c8a0a923b3b2c7e284fb0b3e11f403f801123c90cae13a891c818f35c41958d871ae20cac063880b885a3e8a348c69121e512e625c87468657031c774832b17ce33ec34f847310162dec1358d229957001c4a64b7b8d3e11cc6df8d9c9017123403c84630a024b74690850100da1234431869f08e6188c87d8833105620b448a901511aa2d5c669857b1b4e30f44e6841709ce179c2db926b137619fc14587a5201205dc0cf8d3702d62dec3c783df0692202c40682bf04460e7a5f3c32b018e2c3467d4bc3800e))) (q (q (ReplayFast.packedGroup 6 0x9ac61542c38a6a0a1412f86ef0dbe0b5c16983b50586176c10a804f084e14ce1358c5085870a1412f82c2876b14d4142842b1936015c82f826b18a50af631b89bb0e9a252c44c8c9a850b1a043a6894b057a14d4660853313760ed41428b0d0dca2dea299c2bd0d021d3429a86bf19960c2436f90b906261bac58687bd19821b942998f5504fa252c8318315048e322c11c8b9f174a2e8c33e87d317320ac45cd453386c21a0414280790dd61b7c16a82d3057e0b1c0548b3f06d614d46b886530cb61afc488879d07ea123429949118d021d3465686c1196d1b1601c910a8d030af41429063014a029c0638c7a857b02a414242a78e9a32ea142c74d20c60a141538c65186a314c15e8c8b0ca3479c80891b8857b418c3a682a718ca0a146298c3500720af44e88c9b0587015c7fe42bd890209e429a8623125d0a9e1429063161a1bac36f831306120b5416986c10d861ef485c86c51222015c51486810b7a19445368c2d18960b0c15382bd04ea30c43cd876d05262fbc5f4836317d50b0e16190628ca30c2436f90b906261bac58687bd0dca418c6268c5d18c21944161ca8d055a0b0c1498bc1178e1f4c5e24651a0c6120463083130dd62c343de86990dbe0a9c15c82750f36313c149876d0ca22fd43048ba894db1b1448886810b7a418c51486230d324a5a514c6c119bd2446360874d122233ac7c1842b1295244666c828520c624442158c5113da318a488c6df0d821bbc2ed83090d8642e458686e51866170c2fe82b917c51b1618a8309048e1b0436f86ef0bba1b0c85c8313161a1b9414283170bfa31b45148c5d222e20cc40d8b48850b1bbc36f828500a2417c36288850d821772362c28500a2417c3a68c8b0e9a31941429063090229b402c9264850b1d3414280af19350a1637786df050a07b42f0831506120a140f682470dbe244485c8b0d0dca17f466c428592222c3436286c119160b14142494b986a1b0462346c5815e1b12488c6c3186a22662158cc08d03015c4a582b911311946311868117e62fc448887c70ca1418e5868ce09e9318948074b0d8d6a2c3435d874d186a33042158c9b00a23d2482fc2771ffb0b145464f498dde1b7c2ee88849e6340449924b0d8d761ad434c86b91e62314c5868c2a9e633cc49918cc1186a10ac64d4f318a6a1d346608ccb186a189401c91170b223cc4885494b80ae252a798c83319161db487a80571eaa192c13a85bd113104be43e81e124f6005409792e69bb7174c7fe4da98b1216347754ccf999e2cec30e8b8e999f187c30c8b38983f14346674acf959e0f52199c3330c3e1cd2371c6e309a9108e211841b183d24c62138da88da324c4495890311ba172c36884ba984312742d64c1d88ca102a5dcc43f17ed2e4e232917e8f971f743e58b92976f2edc30b91dc976f2e2430f8b34972b24b47804b8383d21bca21fc43f088615da5c0c03901ef099c07b49b18fa22e524bacb8117061f1c5c2444780e2122c4ba41dd934e25fc22c84471772199c0ee89b0877308741dc4bb58902188c7984acf888a2b3a3ffc4b11ef212c43ff4b8d8e521cac4034b8b97163d247ae4b8b8ede1db47c544238836417c7b784231ef1180e5da86030c0e187c5db4b37971a2e2c59b860116712e2e30d8b8a971b2cec5c7860517192ee687389b0976b180c610860b17752ec61348dda8bfb2ec42fe86170c262ee25d8cbb10c0e182c5da4bb19762187c60e4b13962604f282fc41b1b012d56139877316a919ee020867a9bd71dac894422f882610542d9822f0de646f4288863315d1255e48b8b428b2b14041f9846b00ee059486f84cb1bd615144ab85950ea240b20e9c05b03a5416642082f0a033406490b5057808a47d490b50558a0e222a39dc73b208a1c2c3305053a28e43ca827c62b08d6055c283827f0d6a43fc93986668eaf1d5c3dd503987d61fda81bc6b325a1409e03c8493206d076622292bc823f047c75581d91c29080601e807483f7080400281faa04b17242e28f88a03b0d2c4b881e122be4b9a80dc62724b93af61a58ebca0033c6c1a58eac95031b6482f46e78dda1b9c28946db807a2a02268c6ed0db61342445c3f50906116a0c3c88b030d2de630b8b788397058c0e54ffd87e64a0491849558a1a4adc4aa81a1191e4a1a7fdc4c71fe7133c8f84b63a5022d8a328d0c50ca124f628686f7153624f27f7c62b091e476a5d7c05524ae101a07ec0fd175d270697f89c09f9324e434b4fc7a3d2404c5eb4c27a2761592609c2652315300e2c98bf7890a127a31dcc03105d0dd627a847f0c750a7614e8ffe839711b414381ca86db0dd41b68bf697f30d941b9836f17f1303e3e48c0f184e304a7e1c30d063a048a46cc263222d1d1e90b88d90e8d0576231815c8f931e943e44e7f88da39fa2d0c4690b4126ee02b89ba8d7b0fcc35e492d836624b2426c58b10993eae1f691de965f057c5974ced817e499a663c46d19d9266e1ef899a922f142491b45418d7e15020cbc197122d31ee3a68c7a8a6b1d34663424b8a6a092a7cec07b24753e6e22a926a9f331d5c22d4f91895a464a0e4c50700aa132c1a69059039245ea7b6c47f202e225c006921690af042442b497b87da25ea7b3c48102f244d4415807f0002000c9164f65891e434a6b0c8d51ac2234a639c5ed18e53d8e37685dc9ea7) (ReplayFast.packedGroup 6 0x6dc97649f187f20fcc5f889f10c22186c55a8beb158529561f983f514aa3e1a5f9c06720ad2fc61fc83f30c0218142fc89f917d627ba5f7c69908a611243498ac30542186c4f84beb8e1a2f125f4cbe9141a0da45224be986ca0d8c5024b838b162e0a5f1c00f03f12746229844104fa2742490c265124124b62328dda852f24b414b4bc785264c521d4c07b0a0e0ea24ebc6dd18491a0631584870d0108b611690870d1d1ee64eb8f728bef0c642fa83ac8b6f17d42fb85b70f72123c34a4bc58bc209e42ed4bc1a03243ea3f8c74f0e161fc43cd4baf8e1a176a5d4c26b1d2d2e961358efc947f28fc3ef8a3a974702a46b843ab87560f4a5cfc5010a9101a603480a2845b1a3c1168694973711945d74b9988ca10125c1c4751ac212625adc4c5099a454a5a4cf8b204a3c9a597c6250b212b3e135905687ab1e5c1ea4aa385062a8a378d0df0de245e2372c5050ea2152a1eac3d50dca2b3a509c7810f26082c2eb84c71706284a586c47516b52c16822824d26750f861f0859a916b130c8b088b495ff1cbc396841286630cc43a24aef89064b42558c6b525a525862f68960951b4584261913b25b90c2e187830b035d197632a865d08b529b63cb8ace94cb015423184cb156128a69408fee8503058c14049d193a2199a509c283190927463c08793051926ee21d8648929701340a788d0924f055413d837a8adb15b457748ed8c561184359873a917b12dc1f5852111d223b444b88bd0c4246c4194491191d62324963852291a309fc0c7489b89ea28e244cc50d027d04b602380b90259207640e887f9eaa20de3888d6c8003188c23a826b052619c400280011e6249d240ec81d1e8e35b42158f5a903b35b440e80af1bb9207640e8f5f015238cc3288f1d015e37746b68f5b168a03b42de8f5d0d36188c1359296903b11746b680391eb602a440e80b11c663c747739203168a3d742de862504d62ff494b882b0d4e405c7b082f1195e3d6240ecd6d007202a40588e331dce20747ae88371eb2484417848378c561aec22e8487093e15ec0588f5b1ada00e403e83f3241a32bc6018eb502e21cec7ab84f9199e2bac15b92c4903b35b47ad823904e2171441b4221895a08822b4c6230ad11ea62ab828b0f4a1a52388c42d1eb51bee86c8bd68de30304029816705d6131407546ef890a142422d46e588aa483c921407180e217bc20b46818d661a52337c4930a61196e3128269228118d61ef88088a6314e4298853f228917f631586b51085177613891168497132412545698d36164229dc46500aa307448b8dda8a6b1dcc57540c38186226a1a0c341124d147624786b122650bce29d82f2864f0cbc37d81b5064e422486444798e060dc417043018e1e0c0219dc71106760be21bfc4730d4a0dfa12ad1fd08d6175c10592a90a7e095222cc4ad1bdd115e1f2859a876b1d8c57542d985b202f464e43178c4e11e4468431582120c4e05c922e85b330f42158cd885af188c24088d085ab0a4c02182630ce10b4e2cc849e817b02f466c42bd8f6644c20d3c763224102f61da874d19761174161851d00fa046c37786df062a0c4c18482d70de20c5c16a82d305b2048c29a85f50dca120c24f857b017a008400c807b08ae116420a915b034e2f942568c030ac2135434a80e3054a0abc1558893073e08343b18569199a2b8c29340bd82361bbc18a85350bea120c22e849f0dca1b7c184874107e602f420a910717ca156c02b91fb048e17745d940bd82361bbc18a85350bea120c22e849f0dca0c5c28e830902460b0c03e83f30dbe1bc416982d9002e456c20384ad057a17748fd862b09e614a426a80e3017a48340b8827d0ad2333457191ec8ad300e40218c2e817b15ec2d3899b017a12f466642bd8dde0c5429a85f5002e456c02c811b0906117424f857b0a3a0b0c4dd85fd057a09d415d856921fa300c6348c3d18fe33443d481b08ad30c5c18481230dbe1d0403e86eb0de20b5416982d909aa416c07181710c6a16642b445fd8dde0c5429a85f5002e456c02c811b0906117424f851d05820adc2fe811b08ba127c16a82d30c6a14e45098b3f192918d636f86f109aa12b46348c7f0cde494c66845fd93760c5c18481230dbe1d0422e82c300fa046c37586f105aa0b4c16c8c030b3213543cc80e3065605c42b4c6f70ad2046c66f866f19ce1dac15845358dbe0c243a0845d07e6046c37786eb062a14d424186030826105c24f82ab048e2f94010855b1376158422d81ad0c6914d661e84251965147605882a6876b02a415342c38e9a315c0578cba825f38dc28e412d84ca078440e812f102e20e443f8097025a4b9a07cc0f901010ac63e48c1518310a1622f8c0282370a1408d86c105620b0c1da826518bd0ed6142811b0d820b0c0f68a648587046c360828504be0b1416182bd1e790b0e08d83090dbe1b0c85c86bb0dca1b04142825f0dde0b1415e85dd0bf90af637786df05ae0b4c106801d00ae176a158c0af02370a1437586df062a0c4c1848317057a0b0c35a86bf0e9a1b9466487bd2172332c6608c8b04c609846298f55165e072c61a824718f631bc08d823902122bfc5828b030cfa1f4c57b82b115f10b0e15e82850a6a1d341328c8a857b0af416183b50a6a0a14660932100ae417c1358c5c85870b0c1dac535050a30d4991805720be)) (q (ReplayFast.packedGroup 6 0x76c4d780e503ae26440168a5508a611041f9801f07ee112401882db0602254c071832713661e7c38584d90f324b644ca8b4b0eaa26dc066839d0fae3a247428e6504be13e429188f10c4a440a193c2db03b626bc07281d7132200b452a83f907e60fdc3b187cd171626dc1d08f8320ee1dac3878e85019a2652180c1db209226ba0edc0e503ae26440168a550fbe1fac3e987e9136626744db89ab0f3e4b6480383610e2a1c5c4bc8995130e0c9c4a98c2103b62672072c1d71322295422883f907e60fdc013844900620c0407289af0fd61f4c3f4899d136e26ac29b872b0e6e401c3a7811b132a028c09f89790f060a3447787171316261c1b18eb31c620c9c0bc895303b63b92072c1d713220c040168a5507f20fdc39480e5133a1fb43ec89ab136e0e4608d87830fe103960eb8991060212cc4a98537132a00c400f80e507e6246c4c3838d819a3a0a180ca5508a211041f9801f07ee00c44d9854b0fbe26bc180891b0e1e135a1c0c1f71e510bf61fc83f50789075e15d82c705820e040168a5507f20fcc1fa82af07220e4c05480b1015e0e344ea8a0303ae17c450d812083af114c1fc844907ea075c34982fd07cd0e4e1c986a70d563de21c9cf930d5a3dea1c8c3f307ea287c1c680af08450e365e4826b17610e060168a5508f217d41c8839307020e34302465f93fa2af45bc8a508c130fcc7c1460587e60b1c16082af0c021c843028f290bfe27544ef824913b118163538a1f1572191c568460187f20fcc019801f024a176c176820c8beb11e401683f3058e0b044d5897d0c0a184430d89a5134226bc386908e89af038c26b42fd861a17d2120c3f307ea338c790423d84820bf411e45ff987607c40f98a4a8bf31f943f58ad889d713ac56c87eb155d17de0668e7a8bcf2b743e68ad889d71f7c3f28aaa88f30fcc7c043c58d0e17c2154c9fd0f9a27fa151c56109d5075e22983f908920fd42fb41d1950e17ec53e4129864611e2087cc4713f900b66258893021e0b641fa83f90be229542298441005a112415181d10cca474c330827904fe075c09482a9157217ec2ff8acd20a227d2154c5f913e218048288aba8253097c52a82a305b20fcc7a58f951e7a379c094867516ea31c20ebc4530882224c08782d903a2199413f827904be198452a82a3005a11241fc91d307ea17c41f983e9004e2b0455a81d71e963e5479e8f891bce1a940218f79048a31c44d28f8f106602c440d817123161dd471f41d793e218348288ac283a3114c2208a55021e074433386bd0546224c1fb8b6d186a075a151c3f507f217c41f98c99194a32a42f486a11581075e52a81d10d7a075c150c033003e246c24b820c83af114c2208a55021e0744333875507ea0fe42f8889308a20fcc0188c25054230542f382a315ba29bc3f3860115663d2c7ca83691d7a19d44db8a53028a290c1e281d685471f3c1518a670552092451d45e795861f3c56442a387e61f3c33989f90c0a3e52150ca5503a2309422984410cce1d545668ad514c61f4c5418249055e28da0e8c3f907e62f1432f870d186104867ca82931c7d043e4498a5508a611041f9844907ea1ad498885e70542328c087822d186a3142087c60907e6179c1508ca307ea3dbc4498f4b0892114c35a931114aa114422083f9005a009c018866523a646cc330825f04fe3e240908f3d0ec6379c0948c71106620ac41888a9202e40f4617912905be3e3c74381d10bea0c6445b810f06f23af43ba8145151238fa0e8c25f14aa114c22483ad0d261a3c45b82a303a2043c3f38a868c130fcc2f382a11946224c7a5844908a61ad49888a5508820fe41fa830d0bea1a4c8b4868f051638fc3048c350cca46cc12f827f1e7a379c0f08c7105d23602304c4530882199c1518c028bcf114c35a84410e750a8622484530d6a4c44449844107e62fbc2f386930d1e24ec30486050c0217e455d89f914ce0a841548ab11446313c543460988921ad45f785e71126114c347893b0d264c4422083f3159a298c2fd8609157227d415082a91562287c5418c4f986a0d946494bef87ea224c16c8c4f0892114c35a931118a62fbc61a822c97df11041fc84530d6a0fd43328bef09522eca629ca550d6a114c2208c519862199a627c6b507f20fd45668ac10952187c4fa4c3588a611041fc802d089244643a790a29127295422983f30892224c6528c3519521ad49884c3587e60fd464c872d0bd21a8456086c11ae12b1e61a8ac6989b098c58648939126312e36089d0988f278c3ef89f8986b2b0c3ef8a7e93a30fcc1fa842291270b644e841d188a2007c018874f127646ac08780e901d629e40e88892856b1d3c60a412984be295455c812915060ad456687d315aa1d3c49d9091021e293215ac5c10e1629341468755021d04a615a812913ea07d45264c339b523dd42c78eee98630aec601cc0315a22b343ef8a82821f29541b18a0914c61f5c3f48a6f021e299a617c76314aa28141be8a4d0fae1fa4529810f149d30b63a78c1515aa1f4c5664c2b94921f645294c259456287c3e78a22982b30543eb87e915b9306660c87d70fc62b8260ccad50f9a2b42449d0071125305654787cf150d300e6018a8b0fb62a1a601c7e90fc62b625fdc7e91555286e3028a1a97eb06049094bf190b221f45fd4beb869604d24dac9b52432) (ReplayFast.packedGroup 6 0x2a2c29e853f14f229cc382808913c612a43fe8a7f150e07443e88a8f0e561e0c1208a4509ca24ac36888dd05fe0b7c7a3408983ae29f40f98a8b005a0fcc0958f830236048407280e307f20fdc044839b05421e0c2ff8c888113075c07180e503e62a2c29f8a730e0a14f453c81210a2a090452281f501122a1c30a81d481130fcc09081d703e62a2c07180e50a7a29e41208a4503ea3c6c016870b0f361d5452b8be901120a22120c1d7005a295438b85c10f362a1c3a787d1151d07ce0eb802d02560fcc7c18647057e2832095c12101ca038c0eb802d14aa0fcc541812b1516300c3208f290e86278c0fa81f3148a0dbc506412b87f20fcc1fb853d14f21f543f38a8f150e1cac3f8878302d20e6c65385331419048607180330242007c120868906c2075c53e802d07e63e0c1508a450e0e04ac3a18a8685430e641ca8a8b0c8e2832120c1d7024229f40f680e50a2a038c0168a5507e6090454586ff1f061db43238a0d05422a1c3ee8a790a7229cc095820513c618543688332825729f40f683f90066007c1fa8a45042604ac254888d14fe240c2fd85af0b950a86120812101ca11442208033003e0a842a1870f12361cf410942a187e629540eb8241151600b47c1876d01ca038c00f80310a7229cc48d9049148a258c07485f684830484072851501c6075c0168a550a7a14fc53c8a7304822a0c3ea87e7151e1fc4543424183ae29f40f68033003e090454390511401090638281d7005a29543e88a8f0e9e0bf43cd8a7f0e2e17ec52281d58da21392090c02d07f20fcc09081d50e26176a0eac1d7005a295454583f31f061db47a3412184ea038c072815903ae00b41fc83f30242075417685da83ab2a2c52a8033003e0e7c1068497150e1f1c8018a8e82430fe41f98dd881cb038c0eb802d14aa0fcc019801f01ca0484545879f07320e6c0ea820d042a1c4c84a84970f320ad454141d583ae0484545802d0f3e0e6c5068399148a0fcc7718c2914fa07dc120412183ae00b452a83f30242049453e8b490ed63e0a090c1d514aa00b41f9876303ae300c7c1876b150e1f1c54782a31f120bf453f85e902423e320eaca55005a0fcc5c5891b0066007c13a82a104290396071802d14aa0fcc0728b8b03aa0e54170827505590b860ea8a550ec60c9a156c3f314aa00b417082a30fca1f8c3b183f907ea0b6c15f8c19154e2ae452681db153207d44fa84a905590b86794876b1e4d0ab62078ac085470fcc1fa8f710ed63daa0edc3f707ea0a8a0eaca55005a0fcc0ea81db05b63e0c3b58f27204a099450c41db94aa1f7c01683f314463e0c3b582651e4d07561f98a55005a2e2c019801f03aa180434441d58066007c0ea849703b5075652a87df005a0fcc5118f830ed609ac6f280af13a1039607181d7005a29541f98033003e03940ea879f07320e6c15682e1042a1c4c84a8c2d0f310b86016879f073629541f982e11852288c3f482c5143d0b86016879f073629540af816302aa0b8451187eb0fd2285c6108a1e85c30fcc1fa824104ca3dc47788ebf1d12078402385b9014a3902156c1d501c600b43cf839b00660e641b080e514aa0fcc00f820d1dc60ab461482e10066007c10683f313b627bc0fb83011e510b862ff8241815e0902156ca23140a275450c832f0fa61fa437e85ff0c2a28ac50f82e10e6e2234501887702e5075607281d501c5009e52a8ad90fa62b840eb8c030bf22abc1c082ad147e009c090cc0307e60fd435d8422804f29540eb83f907ea12a456383f3004e11243e080a30c0e04821c0c02d07f20fcc019801f04220ecc10641d594aa075c60185f9155e075461041f187f20fcc0f881f314a22af438d85e286872954193c1d7036b0afc60140e581c603940da832706860dbe1ca85c086870c9c3a18342819b03342078e808687294401682db157a0fcc4fe81f51e490b6e1fc83f305b50c9e01683f907e62ebc1f98033003e00c448d8a5104260d0c5e18a95209225cc074838c836b00cc00f81b50542076e48d8214836b039451380e3005a0fe41f981db036a0b6e38685e283b70fcc2e0833b02c630a20dac0e5157a289c071802d14aa0fcc528836f03ee3ca41808f1a81cb038c0168a5507e600cc00f83f70f3e1c2c3cc875507320e6c07282db042a076c3eb81b51572292c54f8a190ffa12cc61489ef12d2058c0f884d91ce6033454841b58fae0e641cd8033003e1c2c16d821507e60fd41938a49149a28142598f830ffa30a431e895d13b605540af85ff1d5a127476e8f211e4e3c8c0da846f11fd0c9e3eb8399073600cc00f870b05b608541b083f306461c1c3048301143e28243fe89d50bfe3c9c1708625110e193444e890b09c640f4979430187e60fd461481f702aa057c7908ead1e4e3b7427c872511d2029480b8b5d1c51076e071802d0f3e0e641cd8033003e1c2c16d82150f321d3c1f98a2b14a6076c55f864307010b6e1fc83f30bb5076e385802d0f321d3c071879f0732294c1cd8a2b00661cc452a83f3003e1fbc56a89471f061ff4475866b13fe30fc0f881551d5a4bcc79340e58e1600b43cc80330f3e0e6c3a78a5507e6007c3f687d914562b547c187fd0cd630fc0af80af1865038e0eb802d14aa264407281db135e038c3f287d9136626dc385874f0f31038e0ed89af01c6246c4c340e3933a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c2de881d05fe0c240a6830b1d3e10b4690430b90564054419887114b63ac427d8e68861339b452d8ee086032e341808d8284a315ec35f878b171a1d342c282ff09821c6412885cd0986360c379830187c61ec43a0880684a31d342de84c10e3212b43c58469173e140435f8b8d06021134315862f0c5a47cc7c281eb098a15d4741817721f60104415882f202e211c5e38e3b1bbe35f41288eba86031e2c35f84691086199c40e825f04f2020c792883303c2010c40d808f1d06054c75d834b01ee302c1458f651f090bfe2de878b0d7e11a466a8f7f0bae17342e98f3b22c2010c2a184ad09964aa474e884300fe3d6441782df011e211c48c42fd831211fc90942ed815e37ea170c62d23b6134216dc05509a90b2e03d851124ed07ae38c914e839b13e488640d789fa07aa069c0d70006034a07dc06708f648b400192148143007c0a98507017e49cc676834d08d601347ce85490142159c0e6830b01f606ba15cc46914f61e5c47240c7a2ca031a15ac01f0eb622b484242ad803e455c7cc87be855306ac03442a18906117420a8d53082508f68cd8406803f08f400f82a10d862742150c2a1047a007c1f983f51ed227442cc85a31efe3bb423b8d7d00c202bc0548de31c760a8e01c8bf485431104224849f13a10a366d182559e0e04247504249815e37f2120c1550f5508f61fa8a3c84133c142c28fb6840f1d3c38591ba840b146444b41f78e521cac404408f808e023a0fac45521dd0486139812083e70fdc37741f18d72115a06fc27d01bd076e1f6831683af2b9412a41d586e60db2072c7d701c9038e28080e28067010401941d1890e40da0dac45f158905ce253856c80e3122c03841698d3e1a0a095c269150904a62218d22811f09b40474121808227ea08dc26b14e9043e2228f9a81cb1a6460840e388be24d2066c03b06a1031e2398cd2811306cc063403384e6281a018c455112900b60c48eaa804f1c5c3aa83870f35007e08d80cd006207b404480e501c6075c0168a5507f20fcc00f85db0db21c4c6018027149e2b642f3832302520bf41e3888d158e28fc43b8033021e081c511824914ce24ec1e1815906bd00ce3058172804f00b41f98a55019a075c00f83f90bb61c4c601808900621f7c15f8026803f046c06680310112039407181d714aa00cc00f8213042a04ac09087e90fd614f415c8aa68257046c0188033003e085410980cd011203940718a5502d214f455582b9025505a6018801f023600cc10980cd042a075c52a81218572300a08dca55019a075c01680e301ca022408d8121180600c415f8380824300b41f98a55019a038c072808902363e0c0188209040a009c3ef8abb0c8e288a066c743006200b41fc83f30066007c48d8baf042500c607280e3006203342e0816706750336018808901ca038c0eb802d14aa0fcc00f80cd0fbe1f4c08d8c03036a2b845138c2917b2055c49d82c514d627f40f890008237295429e839902410336018808901ca038c0168a550236033429e81218e2e426c0e8411b87e605a41ca8c291445033652a802d07e6075c6018f8315b21db478d82bf04ca288a018c1d7005a29541f98031019a046c6018f8303aa2b64323812083ab033401885bd0236038c0728a55011213ac29c871f03ae300c1fc83f70fbe1f4c5288ae120ee29ac1b181d506860e7a0eac3f31e3607d40fb89fd0572289a08dc0cd011203940718a550a7a046c0958bfb154d04ae3f687eb1599046e52a8089019a038c072853d03a21cac29f803107f20fdc08d878303aa1fac52781db03ea07dc09582b91445076e0e8844107e63c6c1e783631dba299c95f88ee83ab046c52a81d10e561d3c14686f50e6e29245558a3303aa27ac0fa86150771075608d872b0e9e0a3437a83f907ea12a455085fb06461cd449588891fea0ae450b41d183a22acc3e98aaa83a31fac3ec8adc825727ac3f589f8819b022407280e3005a2954066853d0e1604ac0e887f10e7a27ac3ec89fe83a31ca407283f907ee1e0c18490b68257033438580e301ca14f401885bd011200b452a83f302561bac643879b073617fa095c70b0e520fe41f983f70f060a343f88755185607d478d836314ba1f6453740cd806216f406687430cbd0336018808901ca038c52a80cd0256295401683f31f061db4018864701120394071861703a20afc50241d18dfe0fcc1f483f503ea3c8478d812902ce05640b4888d1ce63ab46028dd3120621dc05c80850b9608f441585b1266d04ae37f87e50fc6145460c8a4d154e076c0fa8539153204a454984a1111e237c25d40cd80621bfc0448a550fca039428a80e3005a0fcc7c187650e86276c4f582a9059614e40ed89e513ce1c9c25084bb11b6238441188210b7e04a2018c08901ca038c0168a5507f20fcc00f803107ea074409581d505b62af452589ef0fca1f3454f8abf095214e40ed8ab520922a4454b896901d203320eac3f3024a2af43ef8aba83a30fe41f9853d03a2270c54f87eb157507461fc83f70e520b6c54f87ed0fb22ae41c88abe82570224072851501c629540958abd14961f8c3f287cd0e062ae454f8abf0a72076c5488a97094212ec15f88e10bfe2084094412b805a0fcc0924121857e288a044c02d07e60484092812101ca145407181d714aa0fe41f983f707ea29f4095811b03e6) (ReplayFast.packedGroup 6 0x3cf46cb9259231e05dc93e8839105a2362151c46507ee39e4033847b0a3e0a8c0218e0f1f8a2fd477d42a39ab23b7c1518f3286ef3ed417e8ec6859f010c63a425383161a0c05e80a300ce11ec28f840d0d6a094c1168e0f1bea3b2c7e281cb03123d541a58380845b119410d85cd00aa18ac2479311045a1edc8c18b9884a7147c129894b1be9094e28f894b084a33e20c5c6830146019c28f83ed0d7a480c0c586e504a63cf46e88eca84a71af428f80a30d06480c0c586e500ce147c1f684251ab2374469a418b8d06028c35e920308ca019c23d851f07da0fdc36781b30dce010487d9213106620ac41888711152405c167903d203e0ddc6618f3d1f8a062c11f82530c5609f406f8ab10dde3f2a1bbd0fb1056405c80f8831207a019c02083ed059e20cc454887108f6484c0d9851f0dd6062c11f8615084a30dc37882539eaa09b416f8ad303c2094c1bb81f88de318ac13e80df1562366c377c7632251185628f86148dd7147c2128d948dcf147c372ce95084a347a367c06708f6147c36786e5084a3bec5e08fc48dcb36545e08d468da30c2c79946cf9cea39ac749804317e91af634180bd08ca028c033851f1c1e331474a8df500ee09fc0558d97236a3bec0848a2924b63f1230bc40d261e185a344cecb05fa3f1231ec267010518a6033851f242e2d74764461788363de2185c2df03c2296c30b81f8814718ac28f840d0c7a1a0c23280bd0146393c35a920307f20aa479e84f30cc2010c3b1807f106240f429284ad0805028e34180bd08ca103418582a90436028a185c51f0c51028e34192030d6a18f428f86891eaa02f4232807d0c561034249830b05360fe412f928909e6020c419883110e240f415486610ec6081c29284ad183a005c05380a302ea0adc1e4856f0c1a455c3c282fb0c2a10945c38d1f0c22296a30ac4251ab10aa635a8493053618ac9888465123a01e4514865d0c2a421c18e830d014e0aa2344c683017a147c206827d06163922343c51f083a38e2341c40d0845061e0c381f88ceb1b3c339c6e70a261b742f0466f8f6e1ebc2d346478dce0eca31ec6470c79197e28f8e488cbb01ec92c83b28c8f029405486438a3e39c467c4641a0560802306cb39166a183459d463d8a3e36f40578e4f0c531094687430b923a029c396830a8c2b0c6484383ac8c17142c551460180822ff2127c07b017e02f402b827505d618044e385d125bd04de42c882d09f24a5403f8083049e000c09b4609814e3442017c275005d181e7e890fd1f01045645181148c0b4b2487d460183ce460c3a542838416133c26391f308ca175c14143bf88d20efa2ffc4cd248517ee2658a6514f50db602b836c8843132c21086f08bf3017c10644b388d21ac425945f782960d540a0450b8986082a27bc62f0a15116e27b845a8beb097c48845f1869629822f4c5890d562c322f3c2df01a5178e3d292888a9b153439f45db8b06369a104c2091fb1172e0bd81cc8b831f8c0e142058c4a08148364411891e019c80b88c5013249f414581770d2610448b345bf869202d453445b99fb23f9428ec62b0a3916c68cb8b728b5f13d42be8bcb16cd168e6bf84df1b0915b631282650725159e280848f222633da2aec0670ab90af626b82bc8abb14e440c843b1739152616f8a5b0c22466229fc0470a71057e0af87aa85bb1c6c16e453d808e4a9229cc0b903c20d2c40b885b22850e4603383908a670d2c09a88388a2309ec0b1837a89af123c26b450b8a160eca248c4911bed13ae35c900489af142c31983b288b3135c22c8c8c89cb175c44244e3892a108a26cc6630f0a47c226bc7731376085a268c1091b8513060848e0a897716f452d413590b221f409a44b38c56472a1d8d043120e0ec44e944ab9d3e04bc76944a98b1e16147f844a7924e207224bc62504d2125a250c00f141d125e3b9805108ce0b9420384ad0b7a44246464479817e33b41e2446f895a4ac2225c48f0896444a22dc62911910e261c482c888af123c1f18453891e4c4481a83b288a308a401a432f865e3bca21ec6b50879112623182790416175c26192a90cd21dfc180444184ea29c221ec27d0f024b4a21cc6ab0b121cca141c283142619a200fc01f0cb9108600f86e485e7007c1794227803e089a207c01f12a90fe600f902687ef007c90643f5803e15721f9c01f11590fa600f883e87c7007c3a843c7803e4b3a1e2c01f1f390f0e00f922a8773007c81743b3803e116a01ac01f00690e863d985a4873b256c484837e84571434115889887332134787439584c2462a1c9c6a920150e4686c91d0871b11ac0ab80c5240d07f6009843918ee07f21c3c4f90afa47444888838870346948c2435d8ebe0d721b9c4f50afa148a1b7c52b08790db600f894108c6124c03c8407080a1744337824b11690d463968a20868709ec5ec430984c20c2219dc26114b50cce0528e20865f108478243278a06130c25543178a024aea14ac1e104ca189414a89328617007c23291b5156201e414d8493123a409c5148751210e495c18e830d0632143c154430985263cc48c54301842200740f4871d0de50b4600f80bf00aa00d2167c2cf05a2204a17fc36106ba2cfa112c225210d09462bd825108d21e2c2e6874d0d7e2e342e991610a92150c954866704be020c41988710986495c18088430996)) (q (ReplayFast.packedGroup 6 0x16042aa406180c2356c030821a814706040c54061808e01846c380a300c233ea06ac5fd0d6a18ac1f9850107c20fe401085d30b9a045c1b340a3808603c41d480610bfa07240518aa90aa6109c5548043010220ac2b790fd01aa24e469b45538102168441540a38bfa1ad402183a90e9a229c2a98d7f1a723d6455490fd18e207840518d248b43344c49c8d3a8adf343449c8d308aa7122c315931107520fcc28083e107f2008414581170aa6174c2e6836786ce1dfc3b045538aa634c228ed10d1a490186048806108af011c405406181e2072422b83a9085217f42168bdb222e20cc415881b202e01845eb8ed280c338fc70c8e3521fa07840308e0c88af1d342fe86b5075200f416d83f9051610b476980f70e210fe61f083f300421404245862b262211a494486930f6e17b41b387910e32150c2b090ce87c30fcc0158021091618ac98884690cc21e443bf8c7306cf1bcc27390ce85b710b47ec41c989161ad41d4846905360724053900925120f240d5810306b503c60788d5b01e2086e2168f3c81e303c410d8d9c83931ad424581c8843703c446b41c985360fe4804856f251103c61b382db01e2086c0e4857d0086115a0e4c62b0086109c6cf83e10b1607221f0c4750c56010c1f08465077234dc27c807f0e662bac41586ad0ec6405c80a8da7126e07c46a443e1884e010c13183e1161a1ab42d041c98b12168423283b91a92369c69b851d03920a2c07b8d6c8b4335146c285a30a3a0724698828b0aa703dc6b4421b85b6086c68843679b420b6e216836701e2086c29f848b0c561ad4988842900861d3472b805b05fa3e042328ed300f619748ed86610806101c287871505b50d9e10d80f106ce16240218e5708ea16e4145904b107220b463a43678a7e03c43ff8465091618ac35a93110e9a3f641fb8ed304c613e425e84ad08062e6400c8a28843703c429f836709ea15f423880430436458c47b436786ce14fc245829b0d6a4a2480485531fb10d9e078853f085a0d9a2aec26300860204419882d10e2206c46a919f086a310c24c436790c601e4245862b0d6a0a6c0539289201205dc1e4855d1a96162c1b3455d8536402424586b52512154e2b8835a86cf010c3a68d4b00fe20ac418901510d2109c0e08d7f08ca476c15684f301be2bac7ac876306ce19848c2865d1a71086e35a829b043640222a5c475202e23d43d493148a7f14fc2168549808e361a223c05b17e9035e22380d68a7f011c7d1453990ce219442c901725f512ce23885850aa61374867445783c2098c586860f0c3a4032208c58d02f226fa112c4b7044a0e0a1f0c043010220b446a883310e211d46218bd286170ca445f899e809f0b7c02742b58afa13d48a68b668553011c7cb42a3826e2352116c47108ea3912094c62b091e04a41d941c98d621e341f040d599de341c6848d0b1a0a0784021808501474084030c34b164a2f3a027cbe301a9011e315851f0d6a0b640238077014a11b413f91b515621c4c03080ab009e173c051834308ae12fc5f3904f1eaa07246878e4d1c3e38247288e1302120f3c4c94061808e09fc23680a500ee1ad428f83ed0c56028c0558843097e0f1c8278f55039238ac6878e4d1c12384c01e80610545072628f81c9045a20e442c8db110090a8e27d8538845b3aac6a38ef91f8e39aa023c04724061a0a112c6af0a4d011e31586b5008e210c05141c9a4fa00b428f86291df1011e051851f008e37c20c5c587113d011e023807b0c5611a428383f9078e147c7aa818b1616392428f81c91056021488b80431ab10726033851f202e49f41128177069a0aa40e48085106621c4368921706163b7a112cefb242e3f120e4ce6b242e3a4a0c5c469008e141c1fc851f1616197c28f818b105602140cb81c90551062e283814d0b4201ec23486b50a3e103480b927d203e05dc14588cd25de0ad400d81ad0d062c142038db1044a333c6cb4047845a028c0c580470c8618ac23483c700f2147c58582a321fa147c0cb882b08221a1c7274411a02e147c5ae8efb083a3baa151c15d0c2d065e993808500863c8a023c62b08d2062c1e380790a02123c28f8f550d6a011c585819702d6152c4bf8985054a0aec944898d11220d8c4c44197832e4174151404787da37546e08dbb008e02e41a581e104c21572151c3c7003201e428f8f5516160aa40428833105620bc43882a3108e38247158e4f01721a1c2a485f08553010c0208e74854711ec208418b8546190c20682d90a3e3d54585818b0552387c7158e4d00864c6c4b8418b8a3e0e44799818b1df10aa621186b50536124c944846907f201e431582a909661984156852f0792307400b8ffe8547147c0538ec70a3e0a8c29f8e4f21fa1a1a29fc51f1be2147c58583911f690a8e28f8f550546147c7aa83ed00ce14fc033851f07da2c2c1c88f331ba23a4a1c8c3911272000c8e142a39b762c2c6dd8e4d1c1213ec151453f9baa37cc6e084fb0a7d152e23482fb0e3a1e442a54615816a4ad2016c1810059178e8668970870316f48e242a386962f3a129c4d708a508b628f8ec68437124c0bb809f0bc6155a0c5c0432429028e051851f1f65028e28f840d0146019c34180bd0316094c73c821b0d6a08b415180431c1e1a22151cd591d5e3ccc01c82fc843739e4232821b017a147c1518e0f198a) (ReplayFast.packedGroup 6 0x1b8a289c0070a9913f687e8d2089c316146a444a986b626e480443538212264a10bcb71042d064e36e8f628283064c1a9814088db13d42c084bc88af21f40f0853d0c2a4b9a229c03915d510a64c18d92884f44ec4b0440f8bbe07aa205d30109790fe63d0905b0bb2102a1f0c0bd04f2250423285d70a1647c21eac5d30cc10bd62eb82f4875b010c57543a984ce2faa1d2c48123450e8e4cf884b12510896972903f04490e8681c8696873320e441692e4871b1d5c3dd875907650e1e2198aea86ef1dbc575437380b60a4c992436b88563fb20a0c14b028108b62eb822c8483090482e807b0765044e4bb811286cb140c1c642b189c20ac21b1c4a9109d094e8228252866b153c14b42838fe60a0a0f5c72f03d50c96476804685a301ec168416988e605a2185c04913690ac60b383d485530c642db429d80f6103a143c481203508be132901c842700ac109422d84f2198a030c061045a08bc5b28ef884a7246c3a1801c80c3018478f8efe845f161c2bf8ef6808f011c9018ee8845b163c42685831e19081e40883a11011008e0118101219d0206038808083ab2dbc5b0836316b1044e49d811320b9069e4ba87cb13622e420cbc19d0539063e397884882bf18340af861b1389057e5c78611171105265af8b4706ca2da206ac0d506d607545ff8369180103963e482b1181e03943ed8c1681ab0f2c5fc836a81031b2c19290ce80c31e241cc4047808e0aa4030808101a904a61d283a3066a41e2040c2d9010103560238d9300c20b64236827f236a2ac438986b500ee47ec245862b01aa069c116825281ab018416c807708da122c13f8ab107c646d48fd812901aa018416c81970252011c052846d04fe46d45588713091618ac35a931100ee47ec279850f0e9249640a485ed0d261a3c3d28207031e016c14582d908da01dc0af847f013220f447c822f09ba156415581810c063bea0c7c0471c9e10ac71c415f8ff23dda023c53f00c21d34023808180ee11b48fd848b07e618ac35a827f15624c445f391190bda3d4a023c04701020dcc030818f198e02043a6815f1aba359c2c481cb1a2e357403b846d23f613cc14391b5034e0ddc2de830b1aa9063e0238081031e0dce10d8d5684831d7c1ac418f8e9a0184094815f0102063c6848d5f00c235742be807708da47ec279848b0e9a18ac35a827f032e2ac43b1837311d224e42a58d2d030205246a0415f8436020612080610e9a0204143815f08460dde236862b00ee123c1d985090d6a46d4988892c84830184236862b00ee057c24783b309ae0204143874d0d6a2ac43c98453045b17b4347856b0825057e0308081198e011c1bb822d1b12362c6c88d8d0396347421386ad1af22d9c02888d502be090442c832f24d234ca1bdc10900b6496a1bbc457045b0184040874d034f01dc23691fb0916331c143862b0d6a10f48da8ab126223d4c3c985ed0bc2069c3794081810215243a68061045a04a6236862b00ee123c1d984d70d6a09fc9888128845b011c040822d085a3eb2116c0470102063c7a8837b00c211b413f8ab10ec6011c05581a906ee09848da85bd0d6a1b6c1168e471f5e4ca4762805b137a0e1a1bdc06108da09fc8da8ab1008e02047a8813b0ec616f41bb82610db6296c746437790de40f41b9842d1f5d063e0528060825304a40c74367a20215f45ca418f8cca428c436413b809a053c0c7408180c202043a6819700ee122c31586b5262211b413f91fb10da0f8c33287130f3a04a4052813b0ce601dc23691fb0e9a122c31586b5262209fc43683e30cca1c4c3ce81290a26069e25282e4827711b443686650e2613cc3a6865d0292053c09d82fb034e35a46bf8d0d1a8a346c0c082df04c22e5a0d3c1a708ea24c40e488bd1e2507262c5895e834f109c689419780ee122c31586b5262211b413f91fb10da0f8c33287130f3a04a405280ab11a20dec87f80170ce61c4c24593110e9216cc27e83ad116e2c4c081813c8103018403b846d23f61d34245862b0d6a4c4413f886d07c61994389879d025202943b184290102035628984a505ca19d2040c62b26221d3432e87490b661a4c145808108ea016c04c883911d610b47c783731f1102062168e3e80c30184797808100c20aa2040c1a7010217f40e480611eaa02041d4848b0c561ad416c9311032e03541bb826d00860d9c11c8d0f1a6a03e46ca437780c202040cb8f5504da010c042883310e23d540f0929b03f216f416f90df1d1d0d9e6cb8e4f1d963f140c4853317ad065e16c80810d6a07240308f5504da0ea44598d7b1d7238e40f0819710560ba449c828b07f23dda0e4c1c90101069e0308df0810301846f880611b26098c04040f180b60bf2040c06111663edc11c80430c561ad40408f7308ca0ee47d98ec709f201fc419883110e240f440181a6810322cc0308fb701e208e402180811056405c7b983e106ce3efc5eb8e4a86cf1ad416c836700860204418903d0c561fd40d385bd201a002c1bb8e48834f11940d343e18d6a0b641b380611d8d069e33081a708050d9e232848b0c564c4403d865d23b619842038403002e1c5420b85ed0e9103c6245862b0d6a018403c829b014e402494481770f4a0d6c26e857106ce020c47e80f086cf05cc8ed40f19eea3bac0788f76822f1dbc45083cf02ee33a41bc40f189ea))) (q (q (ReplayFast.packedGroup 6 0x36820a3c61b1ad9046e34f84731382001c399407380e633ec30d80011a1501ce0398da300aa11cc336846501da2e6420384ad099e131c67d811b09122bfc49680211552105c04191bd072e20ac416830d11aa1d041bf814704321a8c4f9861f159508666b98bcd1a75051e35f8da68237214c6cf857d056a148435185a111d101ce0398da281d70edc98a4073828e02fc10c8073095a368410d8d9e81832bfc085407380aa2e4c19c82f501d5008e2588023023602942588023023610e416c80730181027e3ae861080e7125421c811b014e103404f82d90872046c0398255014e19b42288515091a01b44318079092a2e848048299054a0bfa1b3c48d00da218c03c8ba120120a641204255892a10e408d80a7081a027c21c811b00e60b64246886300f214fc102c46509ee14ec2638b9a813f02241028dcc80e7125421c811b014e11cc28a83670b4a01cc311869f011209545ab809f095109565d09009154a0a942a68bdd04d6373a039c2d90872046c053866d073a0474039825502ee380475084411e0d0956053807304aa125428a85a506ce2e8459186a31fc101ce053848d00da1454232846f02da0d5c6e2807288df029c336845108dd12a646a88d3105a23d425490f31bf911be24688631742402423786ed25c62dea237c46502160e2a19ec06d10c6093c168822916f5030606084950112029c41b861b1b99042e23285d30215030605380c1067a11460bb842d1d3e37fc78284418b160f260848ec086af123403680790cda12541b385a5013e2d3c22081ab06320f245c2867d06ae2df2220c31d020610641abc5f31462191a19ec0a7091a01b44318079174240246e28299054a047428a81750cda125403982ff8a7e09062328b6323b6075434685ad0832139c49684d883ab119427b857523b615dc27391f30f7a24b43c2866282e7123423280db0286006c491415f82e60d6a06dc3590eba0902039c515092a0d9c2d28b3300e62bb2060c515014e282c0b8866d0882057c1ab85e50a7e01e40368055006a030428a8171091a218c29d82e101b6157c41b82ff057e0aec0ea833d0d46162c78242ff88ca13dc22882c705fd0b8623284f70a760b848c1415f80aa1234036886300f22e848048dc505160a6415782a520ba009401a80c108a23d7459f822308de2cdc823815e88df381c5c08eda88a3119429d892d1fe5110602a866d12450f5e02a8965098e13b21cec0551245046e08d89a2870f4b7c0c7430984fe119c03b848909ee14ec26784c723e6495c33486650d7e46aa10dc6a30569046e10d830901561a7c239811b1d510c2618485110156249c7548373885a12aa184c53f01da08d611a8836859b131c48b428f8e92463a11ac05b085a0c2479e421b8872103410d8091040b10b434f862308e600e41358bfd22160e74419882b105a1dc43b390f5122a206c46a8723059a12645b3820500260fc41f7825707ae22ac465828f1286241411a85eb0cfd086e04885f7134603b40c3c6510435046e5e988d3202e0dca085d1f30cb9041e3518b6a804704442588023014e0ef421c80a501220a6c804817710c6023416c80390882162c8798833105620c41d5838710e2206c80a8869037e0704811842d19ae3a7c083810b19b63f947ec8f65033e111431986311da6460c08d81870c51110601c829b201205dc036851508de163c03f8eab105613e4486910d202a0e1c97c80b51e0611441218f051e161aa483686b90882259a228c039070e0a6c03c842d1cde3c5c02a845109d5163e0cf8f02894f09cc301446f80720a6c1d58bfc8873147c40543bd892a011c29f43ab8afa11c441588f5095105063d98d2e827b11c42be83bc804712c44d18111004610b424a863e8047129c0a0846f085a163c01c805b08ea3cf41d592cd04e220cc415881b202e412c04b828b02ee10e47ec82fd0ab23b4c7ad814b03c24b9c1a4802302790eae79e82710755129e24a8047094e17de2168fe0894f11bc0a0842d0072016c25385f71fb215f427a821700b600e417e862504d62ff44158a391eb63b4c13a814b130117de23a85b18c4a09ac5fe867110560a2c80b92270871129e13583ab807217a47f2414187560242061c1950a1a0c1488a85f7018a45e413a850d0282030c18244398d7216c210bc273042d0e1e2c4876b070e10e2237c7ad075702ac1d586390cbe162c2538475234620e417288eb08dd190e10585d71ff518e61d589a30c723aa21d5c3ab0c85197e7848495008e3c1a321c495085a3f8c31fc0471fc1129e72d8495008e39621d5c3ab094d18a64ab8f3c894f10b476943ab894e10b4782858b092d0dbe27a8f6c852b09a41b7421da59a20b446a883321ea1aa42e28b1717a5061e13881e112660a541d5821d1162061c950461b8c461a7c8074617854a26022f2c5e516f518567888d7c8c231d7c1d9454b8a962a6a307c50d1add183693f8eb68c07403c21d82168beb13e497a92e48be311c47ee45e18f02199a2e7c5f5107116e646083288b6f147c7b445af88c624fc99d45a38a3e3e7a2c7c51f1f45161642093128ae32004041456f8c1e193a177c58508e20bbc39985138b5e18fc289456b8c4a144c5fe455989ea15f410b455582123a0a2a9c02d012d152e67683d1119d152623f84468a7f3f842168da2888f00e422345338dae) (ReplayFast.packedGroup 6 0xeac956400380da3ffc0bb8495008e36b469e83ab00fe000c97c8859029505260e48d4f1a96353423883ab0d521ccc2898082826f029c036829b1ffe05dc24a804719fa33c46808cf302b611c431288fe81af01cc036829b1ffe029c24a8047033e035c67d8da31a92367c1d582ef21f61aa4693411b9b5a04dc69440d780da0a6c7ff819f033205dc0538495008e123443182d101ae046c0a8824f027b08a41eb84188237145408d843b139a13d46d6816f201d046e0e4811b027a085c0ea82ef1eb104f66d68f5d075618f208dcd43042e353a06bc2d1039212540238cfd1a0233cc0ad84710932235446988eb11ea2c8409e8cf509ba093c06b40c38962008c03982d9014e05240b980c31b4a03fc24a815f033a13e408d40c383ea030c0538515092a09f41b3817702d2340c69f81cd1a5505a667d80ff133211cc69b910d1a4e1a8c0b441f5814e214c0fa82051a0634fc6a88d2b249236ba102c853092a057c0e4811b8236368a0fac0a708ca36946a484950a2a16940e4816d06ae34dc2188d9e82e70b6403980c3014e1234431807900aa05cc6818d3f1aa213e42c58205043236e41358625010612f441984ad21ea07d42044219859a1454170828304fa24b43a28d650ec60eb2102c39d00e507d63548db482e7029c246886300f212541ce80ff040a057c0ce84f902e5067675580891a7905ce03c8863091a11cc102811b1a7a36cc0b4c7330932001c151415f9a02022467940c3814e030c6d28cfb01fe11cc69b815f04322daa0afcd1904ce2f348c440c3814e057c07f848d10c601e40618d031a7e35dc27c82171b7214ec25688750979030e246886300f212542398205018602240fa40c39a7a13e4061415f814e0e740af8d031a7e35446d785cb1a55057e429815f08e605cc0614149892a0b64258802300e6029c246806d10c601e428a8149067a06743ba819f0a1a2e84804829904823694804828b091a1254113808902d233cc68a882d0c01089e2398d011b6609520cec0731b4a029c0ce84951b46086e0448d48833b11cc19e8173843633ea0a4cda5014e123428a89e902be05240cf90090c1e0a6475380da82bf125434f80891a8633cc33d8d148293029c28a89e902ea05246d68d291eba3404020807f04ce091430b83aa8293029c28a89e902ea072428a84950b4a05240ce815f02e50526232848d174240245bf8299055e0a9435180db029235ca09bc3ab21f5030e6808f5d1a7a189c133834b0a56220a039c073026e030a0facd43052a3aaa09bcd11015603fc6d280eb03ea249c28881370d5234ec6a68d2709f205e497682e5202a3e420fac4750156369407581f501fe126446a90c50cb635b20a5c8f7096503ae24a80471b45030e24a80b300e603ac11382d900e6052c0758cfb1b4a344424583dd08ea368c16a80c305ea356c13a826b255e235424c85891a6e369c27c92ad0d7220ac50e927e85eb4b3417a88330d72166c87a83468187030c26f8d5b05eb010c13885e91b4d0b566d18d9f16ce2354416856a829703ac0a582279b4607d63548da083ab3d743548d7282df09cc35485591b55056e68086a919fd052e0758d6d19f63d246d140eb892a011c6d2407380e6052c0754137826e35220a5c0ab124e08646a48d11026f2e0c69b40eb80e60b6407580ab01fe36cc41b84730932235486288eb08b2368a075c0510a2a02ac46880eb026e05bc6208308826f03ac233894b05ee36843518d11015603fc244846700ee13dc028827f08e619b428a8495093204dc46a85d7041623ac25685330a4e1d8c11686bf058a35d40fa84e7060104de23984991ab635b446a887d072903ae68880ab01d61a8c272813681d707246d580eb09ea23a471b8520826f02ac0e4847309322354469887d026e0bd46af413788e60bd41ca8f5881d7405c6a68dab030203ac1b7407385b201cc67d410795ae089a039c49500e602ca07fc58b1a9101ce0ad80730672052c336848908ca09f409b81070af616246908d371882369c27c910d01be1afc07f817708aa15cc0ea4107820e03b423982cf05a904de23282cd026e16246208da7030b037c2a085d323e504de244827d060a11cc0c28136860b0a0c17585d7070d061624486a50d4631146db80ff040904de3998499000e010c46a81371a59052e1ee848900f61434182814b032a445400d80c5030a0ce66d180011a210616232827d23b624b41c591f3183a194c38e83a682b7056c3d6410788e634140838d1282b70614039815b1b3e11cc6d083390d462dac682433988e636843518338860f010c62642d588e63cf40838d16859f189c16a415b82b6214c0c284731b421a8c3998499000e478446941858afa367a0adc15b07ba19b405f81e7060e1f0c68882cf030a00041498c491b5a093c2be855d1ac5061616786a308e606144288d9f0673126417a88d2830b09f43c686bf030a0e9a167c473188a36ac12782f51e7a20ac16742ff8c460a4c13281e12322003481942f5a02e0a4c60487f6828f05e40e6407380e6051c67d84731a4243ec4158d37179a35b215ac2f51a2509566a78dbf1a51051e0398cfb028e368c6b6846504aa0bdc31082b485eb205449742b588e634840208d110526253212ac473043708646cf857d056a2dac39984ad0086082c68b4073892a01cc05942198d46)) (q (ReplayFast.packedGroup 6 0x35a05dc6231a4236846ad881d0b8a031c05d40ff8156352206cc003004602446ce40d78ada031e439833a8003008c00180011b3a33ec24a8047012234846d18041018e3684354812c818f12540238da11b461aa45978d5a80030b6400180231b3a000406386091a2233ec6d28863091a05a403c806d0122125406c80d704fa1e5c19892dd255203fc2d586bf0a820f7c2e9819d061a28c45bd40d789fa01042398aa9010a20cc438811b01ae1a8c79e8d7309764cc206cc07910c61234231850101b24b74954862d031d031e6d186091a22369424a821a80030b6401180031b3a0244000810519f6368c6d28d210082052c09b8d49018e369a0a5c04100fe20cc40d84750e661a8c07691e71e79035e02080d70e6504160828da4822325042eb860a820b11d467d84fd0082023424a81111b46052c34c86a3020a189c15a414b808211d46cf8733026e176a088c4890a7e061c3638aa9230220cc40d918b1ab50006011800081af13846cf400199f600046d24091819213f2011c003004602442db80d70a3e029472140d781ae168c055832f00a20d0c28f8467023a04440ab8bd1029a052c0848f2d15ce3d4206bd0fd0b450246001802301ae0244788410f84ca115a048c495008e14fc028846711ae02ac08790fd023a02440ab891317a20afc79e86a915e23b840848e76812343f4028834308ce029403b80911c5a09dc0af84c102de38540288343103a09a41a58b0882df0d744bb8ae882bf02ac1994091a1fa0dcc048410f80a20d0c05580a500ee07b487e814d023a043c0b784c102be055c48982bf056e06443548239160106467068ae71c69057e10f8e191c1a38d40c8834b05be15944bb8b1a821f0d0c216815f02ae3c1440e810f1d3d057e216805b08ea3aa440e815f1da5064671a822f1cbd05be10f8e2282c3135c166808082bf05e49518bf11071035e01180a501ad053617d84c905b9035e011800301ae138c2d1814d0a3e390c28f815f1cfe3e920afc0ab065e43f4088414d8a3e390c28f8fa701560cbc028869f21fa0474088815712260afc0a5810915e104460a5851f025e3b0a06bc023000612c406b88d71346024487e853f1cfe0dca06bc0d7012204444d1869f00b61d1c16d410f82122b9a06bc8d701ae01442448277122602441a1859506e6268a06bc11100a20d0c11a89a2817709bc1c9409181563aa2011c4b10872035c01182d900060244053810f11ae0a6c80481770176065421684951e0a08241e48e9e817710b47828ed301763f62087c29b2012218c03c8495008e235c2b28cf70c62118c0cf886306b6101402b810e80473c4400180d70122008c21c412d9bd216f4312826b21ed008e24a80b3077a0b6446b812d085a008c72b8f3d1282015c231848b05b243f457f8de9080a3f6474f85d11f8e1ddc54640239cae4b34415901704e2122c23a811902ee43f47ec8e9f0b8e3b4c283814d03224bbc0118a2e825b10b4096815f1bd23f942de862504d61aac94b412d82ba00e479e92cd04e220cc87a881b13463a7c23a805b0c4a07842d892e71fca0d24355812102de0c1c326881d1da61f941ee8161131e04b20cac4cb08c6141c0a98a65241505ce4928ddc82bf250402b85010b2e122c88986b903e20f9418b87b30ef6203c273904d22f2088c1098c2681af035c258415ba042325a06bc0d70871052e28f8e8a81af057c00182d911ae05cc0ca80910a7e029c06b85f1029604dc1b140d788e6052c09b80d681ff118c13e879701fd052e03c806d091a218c08d80390346141c1df92dd034a056c0a5873282b71afc0ad41a58cae4cc20d1cb7b2662068c8de9009063a251208dc4630992130c95483e925ba1734297834f0235068e5bd9047266106763a082f9101246fc1cf419588c6218c24680790a024b7429f862d255203640c7c35b0a02063a06cc48d00f2140496e886300da2e8480482a50d1a1064273892d01b1063e273856307d21e442a1410182023c642764173814e044424a80891d51043e280846309ce158c08785430f06491c86f816a82bf268c0af809102e604420c3c5010b2e444c0b44173830e03b429f416f832a23320b4c05708920b141f0415f934602440008110820b09f4421844d020a29b40b080b282b71e2c11686630b7a43cc4198871085a181c40e8e9f06763cf20a5c42d1fc61a947f241378af61e2c35f8251239a2e34954881e81af10b406b411b8cd21b4c0c791f2820b2bfc95440ff8662150a075c02d039d035e7ec85831fc9030e256820a81032d0c8bc84cf084e460a011c10109da143c09f40038046000c039c51f1b0d000e01184b100e60294258802300e601b424a82d90186011c14d8fff02ee035c00180eb1b4633ec04086a91a76073469340eb80da0a6c7ff8177092a011c42981370236052c28e8d388007035c039806d05363ffc0538495008e218c28a82d900060b340d180ff19f603ac04086990d521aac69d8db709f213ac7b282170bde17b489d81d524820f643be8739040d02060538d4901fe01b40d2829b1ffe05dc43184a71ada34dc0a48867037e070408283cb0102368410e8d5b04ea090c17382c90d72094a0a4c82d10b2252403f400380aa035c039806d05363ffc0bb80a7092a011c0e48853026e0524001814b1a7236ac48686a904d61894205414b8536) (ReplayFast.packedGroup 6 0x1ec2074101871204021f1c5c504ca1b6a080c48700f6117c28383b30c661aec161849f15fe092c8ad8b1f002e015c0c984151e5604021dec0570b5d0e2625c848700f6117c28383b30c622bfc1c6832d22b64cc43c1805703250d06590887e86570f8c1de40cf8a1a233c54d80cf1f860d02070c20d07120382040c20d08ba085413a80550d76121c79a8aff093e101c26385a70ba202043be83df0cde18d419590610ebe0e140159276881f135c152c50700f62d6c76740e19e6a121c35d845d01c2127a106c45d1e6a0154263840f080d07761358bf282c31ecc2cc8d2e81c332bc263821500aa2bfc040913b0cde1a5415582a502c200ac106838501c2044c3cf81dc881f1c64243845d0d76127c05e8aff233644ec2d9868f058a1584209440b8f66166440641b580f605642c981b5089633da204c6a70b21100e84c808288033d3c92f438988ba08542438f3505962bfc2638080845711742fd41459dae051209fc13f028a08ac1c4431186220a820d3c49d034d031e24280c68623139c18842d38d860b4a1fcc27313f500161498bb504d6001437c808287ef09f42f043e989062bfc2328403080e4aa4294801911150f962008f4f16a63fdc5d9412d88ba456c0968406862345e45a24123849e233c18f831102450f86911811882ab055443f43dd84f2190a0f9c45d090a07cc49643d985262d421ebd29510724a8a159c2b306c50f262e2803d047224821dfc1510a950bfe24082fe877b015c1fc404f84da013a1dbc043180d0ec623f8552859f120416743a389f20e8a165c6e90595085636f821481df03bc21e401b80364a221d7c0ef15610eb607792d2875703bc8fd43a78d02011a1d2c3af008d07460e88046873b03bc1fb43938d66011a027c041009d0e362648a8c870f119432e42cb8dc20b2a185c4b70615085636b86dd0db2133c5a142118422471c10a42b380ae0a848ad8b4509ce176426a41fd89020aca003c00703f90dfe2e984cf172506162328184805b05dc1a6802c86cf09b46388833105e21c442385e7044212841b3434588be0d121b3c043181907be139808481df1184023401b890e011a00ac135016e02bc0c8801505f20dfc0ab8191036604741848227019a0d0c00d83870f4503360ab887f06ce2b9a00ac18f00b605e41d28839107620a40778859108a063c01e8309044e080405c80cd21ae07bc21b8014870f05dc1c340ef897e097c077438782ae03bc1b9825f0692244c00d92b286ff12fc13d80a086e71204313829303c235ac04d436788d60bec38b871d11f5059677480af08d62f440ab816506750d1e113812f05f10cf632a83a68677089c17c812f031d02de05b8dfa858b120c20b8f15002e456a159c2932062304a05bc13501ea0cf46de833b0cda33ec05b8363068d02de6ff80b71bfe33ec24181b30cda015c7a28285004a04746e186c305660b1415f866b02120a4c57b861f16310d8e2418b4500ae0a848ad85d1094613b418ec31d0be64c3206ad02d01ca03547b0435da4a2253a19ec0f5026a36f419e86c11bae37fc67d803d00b608e41428dfd05e220ec05b88291e8a134403a435b8d820a1219ec33d1b790d5e4b5838d16510cf619e8cfb1bfe375c6fe805b04720bc441d80b7105243f42688200868b1b0c1a2433d867a0d3e67d83479bfe10ac6f1433d8b26117c0d98f4517ee047416382c50d8633ec6ff8dd71c02370c70282390b8a042457e8af915f641143f58b02867733ec19ccdff066710946f6432f8b262e7a18bccfb1bc6107c6f6400180021ee2186c0010ff50c260008428860f00045d2430580022ea2180c00118710be60008ec685eb00046e542ef8002371a173c0011bf10b860008cbe85bb00046cc42db80023f3216ac0011df90b360008e96856b00047dc42af800210ba151c0011f810a660008ef8850700047da426f8002365212ac0011ef5094e0008f7284a30004749424180023a4211ac0011b8108b60008e9884530004735422780023a3a10fc0011f7508760008eca8437000477f421980023bda109c0011f7908260008cb8840b000465e41f580023b320f4c0011d5d075e0008d3483ab00047db41c980023f120d2c0011df5068e0008fca833b00047cb4195800232c20c8c0011e5d063e0008d92830f0004799416f80023cda0b4c0011dbd057e0008de082b700046fa414b8002393209bc62309020a4c134834b153a026209ac135026e052a0a6cd4908563bb20a5c0af1b9902de05b8de2826f02c409ac0011dea04c605580f4825b3d3c207411b80023eca082c0011de903fe0f483e8819f0544017408f85be011406980cf07fa003c047402382ce008a06cc07708ce058206bca770385031e28683b2800322bc00040bb9b8612dc6fd40918a0e054c23c4073869605e409a88392546002c004813104b5008e231842080031854011800100e5000e0ad8c708003008c001849505b200046ce80bb008e368c245846700ee02445e88c410a620b92048c05101220d0c6d08d5b1a42031c40e40bb8002000c0118d9d01b202ec06b8da31882075a06bc0bb04ee02946d2805112260d0c311881d1a2234dc134829306960ec412c40bb817603fc6d2810501ae356a082c051068620da06bcda3014a39fc1308d111a6e05e407740bb80a20d0c05d8db51aee359469580c78b8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec243802708be141c31583b283bb02340ee811f02fe0c5c1bac3751ed10c5e93e92af107107760ee83059de6085e1828eec83bb05fc00d84230c6e023401381dd103a09cc041882b1062405c81e821703022c8493e8f9e842f297c7bf41dd8036108c31b808d004e05fc24381dd042e3da47d086bb0361085e1f6847b042e13cc135927f2311085e033847b0c6e01f454d81770ae2484c0228c2883bb3df47e781dd1f3d06de420803e82ff108c057831682fb43cc418903d105e20a44159017106622a487a803900b609cc3b983c5086a10ec06e817f02fa085c29281b9036e0df403a8709205106c61f581b086ef0e4c7c143138e4a10ec1e841ff8b02019c23d83ed030213d490b85cf0ae106c634b88f5202e226c31081fe827f106443f40ad852a07a2024c44324e500fe1f5918680370124023801b027e0e747418ebb007e02c47768179039a0d6c7be403f809204fc1ce801b1d763a0c01f80470c56378c1e380ad1efa3bb42aa836b062504fe01f801b009218ac023848708c23a0c7bf8fc71d760e247be837b08523bb205dc10900b60dac0d8403f9afa006e02480470162006c09f83a3009202ec1ce8e67007e0e4c0238e6d065e05e41428ea501ba3a6c2c6843315d60ddc3b183a71cf904fe09f83a3809202ec00d804701620e740238393050a10ac0e8857b1da63f441d18f04817702ec0248047003610bc74e8549086302c4736442f817604fe024843f008d02ee00d8049017610c4214805b027e10bc781413f978204fc7804431803602ec02d8049008e1184243862b07124b944159017202a02c4208c08d023e0ec490d8ed08177012421480ba874f09f41d740bb8036016c02483a7082202ea217c44706f6290220dcfa106f63e7a208c0af008d02ee05d8dcc874f01240238461090e18ac1c480af1bfa3f1c6e4401b80363482048c4f50b020242185c28b074d006e0248429003504fe27a84b706d64bda00dc0490726011c00d839d027e0a14185896f1e023aac2fa836b8af60742185c39d21f620ac4178831202a211c81e8d9d061634da09fc04900360e74023813f1a92367469b841109fe369a09fc0490c560f1c67d401b80920dac0238461072618ac6a48d9f1b3a06042c084f5003604fa1b5c049008e1184243862b07120dac6cf83819f9234da1bacfa11f923b0a1b5c049085a011a182c41d1e0902ee6fe80bb24a637ea119cdfd1b9a49a46e4413f896e22e447483290702149a024c0491f060124741804906ea10bc182803b06d6012402d82531dda155487d882b105e20c41cd9017202a20a4434903d1efa487404a80751d763e1c119850d0b1a1c9482981bf086610dc35d83cb079e05dc8258f47051604fc51a80b50cb23c921c1c56f20d90dae0248e8300920dac1bac0b104a50dae024842f00b60c147768bc11efd0c16024824984a602bc6f14049809210bc114c42b1fc10126024842f08563a7a024c9e11dd210bc11480490856016c78290fb105620c41cd9017207a3f4404a84b724de3f92114c3051dd1032e312826b21f2193c3f085c08093012474e847f009210bc01f805b08362fd40654049809210bc1ba822906d60e0c2e18fd8845308a41248375883610bc1ba805b178201244f08f00883708a4182c0af085e0a8e2158dfe845310bc02d8305054608a412842a393c20a8a182c22702620a8e1418049085e10ac20d81a50546122c2184049885e0124182844500b602c474e8acf1cd9111618280b1085e1114223c42b1fb11116217804900b62f041f0c42b1e090c161f0822684530c144f0905704510f8621783e10091110621581a487c3278402d810517820a0a024c42f009210fc12480af08fe02c435d845f090e37340848181093e15ec1f04049844e10bc14180f5015610ac235805b034a0bc441c885924d208740ab8bd100923cf221fc0af1b8510f60588dcc8873367c5e08d4883ff11fc0c0858109ea1ea494840cb93c239b2024c1e104ca172402483eb10d622ec29e81ff0196012a218c20f121d10be21c842f1b46368469084311af910e60c7842f1b3a368c6d08d211afa170c4e790f90d4e369a218c26b118510be0c7842d815e33ea214c0b1008d0f1e03b846b078d09361269045163d109e312826b0ed61a9c885442188c601ec95f83890c620e3220cc47b05290fd63b183d584fa0eb21e8c76b0d4e1922195c32b10fe09a43b98b14878b1dcc2b7900e87371aec142438980f6141c1d94091803620aa013c02701210d960b8804708c20e4c31583a5073619821aac46119550af625282bc865f13fc023431f88fe111c6c7410b80aa11942418f3515fe0a8420384c717ca042a15cc50700f60ecc2ff82b8857b1d4c1ea84d4803711fc1c9901711ea026c2ab828b0f4a006a152c6b70b320af20d7c3f50ac21a2c209416788be110c35b87b30b3246a421f913102064632048c45f090e0242073c4ad1e69009e24385070972009c0738388824b01ec82a4095995e111435b85990f66247c04a8bb881cf164c88940e388d6141c1d98631071a0d9489d402f890e14042c991130d76117c0b380e3065e1334262878324ee44ec2f6802b0d2616ec155802f0249009e22f848700f6141c0a980bf069a229467683c5035e0d541e8831f16b60a9407388e50b3a009a207c48f0b290e262c9845f090e) (ReplayFast.packedGroup 6 0x4246ff82650b8a08e432086da814301cc6eb826500a2373431b801b0d7633ec87e8dc3023a04240508ddd05120b7c58391eb05f61c5c58740a199f61aec0508dc901721bec1428dfc8143006c67d805b0d76315c31b8159036a04046fe8ded05e20fb4087883880a301cc07a8051023606440c780a110fe1dcc1e481d48143063c082801b124e14441a34051803601440c88105068621fc0c780a105f204bc1178227081e0a0a050c191020a0284113811d06120332039c0d9016201ca06cc13100e7036405780728227006c22e8caf1b4d01ce31280d9003637fc62b80730a2a18dc67d80e30226038419941138c4a038c00d8cfb0d7637346e1811d021237fc22e851500ae18dc2038405195e17642ef8e050f321dac3538b2681c7006c67d8dcd18ae145431b8dfd08fe13d41b7837b05e223a46e18839164223246ee83ed010237b206cc07301ea006c2338625020a0a9c170827701c60a0c2478113053a036414082f9027e0672089c18f0036119c03b81050a2a18dc113811d061204bc17c8c8f0655038e0c7805b24b60dbc18488e905020d02039c073016204c4039c1130036038c22e8073091e045a089c0e300e6164c17640e380e6123c00d82e1054e041407a811b00ee0e3c4a0859501c60cea039c01b00ae01cc089801b08ba121c08bc6bb093d044e00d805700e6006c22e848700ae0b0c0578cfb1b9a37f46fd82f11072216462d90fd080a370c125807b046501ce082828301ea046c23f8625071e21fc134807305f209dc489410d8c4a0e0a051c1e124fe204c2df92e6812b02f4017827d074900be3159311070d009e41282008037045c12980b1004e0e4c08b80a300363bb40d8839d1d7605e4017832f1f0e02547be84f90292163443388a11e8e09f46be83ad00720ed204ac253064a3e1c1ce8ebb0726122c2c9835507e6044c7a388550696099c086402f822e0922013c11704a602c408b8f8304a63bb40d881671bc635f402d8039004e3aec0bc807f01ba20ac4188433202e40f40178f7d0e4a02547c3402f822e006c0518253193a06c40b38f831bc635f401c8eed004e3aec03f882b202a20cc40d812b005e3d1a013c1171f0606c40b38de31afa3bb46508c9f193a094c00d80c9011a009c7be8f8102fa3d1c60f834911ce07840678f248363045c7768f7f08fe06040b38de301ba35f20b3c117015e094a078cda11fb203c4769411782ce05fc0588117036206e40ef832f03fe0f846a441ff873a4b944188869008a07fc10b842b072634dc1078da6842f0e4c7698fe5041f13e40bc858d15d622843b183d5103907fe5208d9c83bf059c1148da2837306c40b3839b02fd06c60d8814d1e0906c60b38117037207741c981df088e0e4c051848b036229020efc0a30916367c0d88d9c83bb3c1c6d185491fb506e608b816702fe006c04680270372023408f8d491e06016c0ee41b982ce05fc08b808d0036009c972882b202e06e47e48fd90856367a0dcced105e234da08bc167022e05fe02382b482cf27840bf8ee902ce1aec142826b264e077c4158831202e40f40dc805b085602547828fd11fca324476941b984d64c9c4159015202e01146a48da11b3a34dc2138ab7037229620efcee90d76059c1428045003618941358bfd106620ac41890f5202e40f40ef805b085602547e88fe50ed6193c78283fd24dd077e0228bfd106621c487a826b0c4a36846ce85c320820ffc3278c43095a1dcc6ad874b103905fe0518ee902ce122c0bf81df139e29620efc04517fa18941358833105643d480b8a2d15be36820bfc0451d6e405c0bf842b15bd05fe6a48d9d041e367a0b3cee9015e0a8c67d4117815e0d3a081c47f20b200fa051c0a30162108a051c423003605fc051810302ce045c7b48fa51de63b0c0228393065e05e49728fa9106620ac418881b202a21a40ef8f9f09f216344508aeb07ea3d420efc35507523d4208bc21700ce11ec00d81171f063aec0bc80fb25463df441c835510b221f41d48f4682cf040c051817f0846059c7b48ef31d864b944158831202e405481e839b1f3e324455b8fa90373002404a4167842e0e6c08b8f7d01f63aea08bc045242a107c69b410381460e749958305011a006c21180270146143405f839d02fe121c0b38f691f3e4b944198831115221a40dc8f5104e6045c7d486b70b321ecc8d48577020613bc36e86e90f4244c4403833f0e8106e66598cb50a1a307c54d83490782066c47381df03c23cb413a83210709059e0bf808d0036108c01380a30a1a06e47be81ff1e8e1dcc1398f4702fe023400d8423004e3df4051850d017e0e7403d8571010605dc41988310dee22a44348349022e0de47c383cb02ce0a920dcc08d0036009c00d850d008a07fc033847b103a09cc0f79213106620ac41881771152405c81e86f706922c74158877306f206e43da8b54856302547eb41ff953605dc18b40a381460c120eec47f008a484a051c1dd02fe108c04683a3023e0dd493e8839105a028c97281fe8147023408f927d107a21a441c882d00364b947c18ca11efe0ddc75d839104be0ac45f38f4701463e1a1d1c1dd02fe108c243801b011a009c1d18f691f4a3e847cf839303610e8e211848703fe01141be8393083a291c0d88fd883ff3e0c7bf8f7d06ee11840ff437d80ce11ec5fa8fda804f)) (q (ReplayFast.packedGroup 6 0x2542089c0d90142044406c80a100ce2f047ee410f947a006c7c28041021e28f47b44111863e3ec2087d2c900fd0406149929081f703ec0c740ff8b0213d40c0836f07764a4207dced901c646e410f40f3a54e43ea06cc0b101c6087c14980d8809f20bc423883310e208e413682df009e08840fd40d981b203ca07cc005056903ce05880eb843e038e028817e81b301ac2408ed92095033632881908167118403d848700360e4c31583b3070e0af458f40a38232073c2408fdc812300147f1408f800a3e0a044c0511b4901ae058818e807b211443e927101a1000e5f6821f00060ad4053806b0209000e0018079054e0b8410f80a71ae20674246803d01120444774408984f20a9c1708ee900ae175c105850b24022504044403d9ae206740c8803d004a0b843cb827d091a01b40828469031e01e41538263011e094c87e8331023a0c240ea91db04724aa488b8af50a8620c46e2857b10d2498a047c18f0522075201ec1911ae20674082887f004a063c01e848d04da02144198871011e094c0f090fd044e075416f823903f1023e136818f007a021441788471066206c23482a705c2325c17c82b9044e0c24047408981fe0842001c21f014e041400182b500d702940444025814a03d2001c003032203b47744003814a087c07a8003056a022405381048007046c0c78079043e029c0828d7121e60674419882b106201b4246881b10d240f41318c0b00d60a2c8048177000621fc13e88b304a6009417c84910506169414b8a150fed0096879882b202a13e40e68133044e02d402a80250069000e08d800305f21244141829705c5010e02881dd1ab6367c6a48d9d00860604048807e8143024c041805102fe006c22e8487011a028431585fd0712207408f80a304ce445c419882b1036405c80a80eb07523b42051cd5b1b3e34dc554804301f10286028801b1fb6368c79f8f0700b600e490b883b10523f8411c807521fa0a32049c05102fe02c4049801b00a205fc216805b010602f435d845d090e028431580af2622375c6fe8dcd1bfe37ec1bd92171b8620e402a886b1732127c20384c70b4e16f40c28bdf0db5024e00d805102fe10b422e80b1012602842fe80af1bba37f46e68dc912e2404c07540a180a22cc40bf409382fe121c05783890c563802041c05102fe006c90180af1c0202c40ee40819e760bf475840739e763b842a48d5a80bf3f3c1788f0080b335244798d9e80a3017c058862500b2014431b808700be1aec00d845d090e02040598833105620c487a88711036405c80a8869207a020c02d803900e602848cf83e31fa23c140518fa3041a127c6578e9f0af63f94811921d0e4a05dc04980cd1da5028e80b83ed08f649f407d817701463b4a050c0390c4a18dc04386bb1e7a3ce408683c5084e1d8c40e81611e85020e3128d4901060282066c437014502ce9668a10810301640288637010e017c0588081222e20cc4158871202e0e6c039c05b00e60f8c56f408180a2189402c8d5b1b4217142c8861d254101ce77092171e75017e02c80510322063c2ee883310e20f8c0ea405980be02c402c405f80a209ac02f8059031e046c01c9117106643d4039828303aa0434213876303e2084a039c26b222e20cc40d90f510560824102862503aa04341e287670ee202ca02fc01b017a016402b805101620b840c7826b0c4a016c88b8833105643d480b901500e60a0c247859702ba140421085af044e0be426185672436017c0bb89c90f6e45e40794073a02e063c170801b1282118c0e78bd702ee0be403d850725de031493b830c80b301cc02880590d7609ac312808118fa32047828d491e0200e488b8427106620ac78590f5103604341e2876312ce1d9c3b883df0166102c78140b3a02e00e402d889b05fa073c00983f107de063408a825a81031894135801b017a1aec31b8081010600e488b883321ea02cc07080cd021a1d8c2128f9f084e0f147d481611039033600d845d042a02f402b8fd119ba3e8c07d8ed30786032e263915a816709ac00d80810106445c41590170c4a02f435d845d090e015c059915b025a2d1424f8caf095a1c6426a849b0b7a15ec2848021252e06bc2bc8177023210cc06586a71fae4bdc75240cb9fa24bdc74f40b38072006c22e80b30196109c2128caf1f51032e1359117106620c443490f50036117474f8109168a32bc2de80cb1fc902ce7cf84251fa1020e312826b1b3a368408980830ed61a9c88240818c4a09ac00d80bd0d7618dc050805b222e20cc41590f5202e485c7e78fd919aa0f1440e8275016602041278fa101f63b42059d117105e20a401c811d1d3a042403a861d162102866ce8d9f01060dbc415405980a201cc00d826b0c4a01647828d4900b6445c419882b21ea405c086876301420ec41cd8f028143320c05e845d090e01ec1158507228a39b42ce824b1e160cb43538121103901661cd801b21fa09ac00d80bd090e015c02c805b222e20cc41590f5202e405490b8fd91d3a335408684110ec601ec28391450496456a02cc01b128202f422e80571b3e34840c085c7087215c469b80591b0e049416590cf22b637a431881ea80e7014403e808d0165014603980b100a101ce098805180a202bc05080731bae0144066801b19f618946fd80e318ae18dc0708338819b33ec02d8dcd1b86) (ReplayFast.packedGroup 6 0x117405886bb017a00bc6d18f07005a016c01c90fd01c243cc7d2882b08f6485480b921320963b540bb828b00f6143437b8a9b09ae24ec1ac82a9035900be014800501d60e6c00280eb090a00a435d862b2622006c90180bd004e00bc6ce8e9b1e72010c13181e10f6e445c18582e8805f00a400d80eb03a215ec00280b1065e0e749018027008a00e4017807f1e0a20c44348216808b348469b8d5b1e6a13e41318768805f00a400d80eb03a215ec00280b1065e0c941ce92030d76009c01c807f106620c4438903d008a08e401740459cee3ac407392b0805f01f413192a1188616f43098365171d00a66d280eb0052117403240299fc600a467280271d4633846d2800501d6121401784f70086018a017c0271d46369401c800501d612147f3842b005e3d147ea82d3084e3faa021c05501962e6a018c2930b0a076a017c01b1f0900b675180511d410016016818f006235f422e802f188230f40138d21000a368c36083dd059e356a018c02d005e367c0218d9d008a00c40358d48808703fc0218d7d0732063c0218d7d08be310461e80271a42120402780671b0e120c15c8380809f025c8e88177069a34da021c02709f900b601689ed005d00b6021802f005a023c017804301f219b40438363000a043a021c043005a3dfc12980b10a923bb2021c0bd005e03b4038802f008603b4066866d00b2042c02f804f19ba109465a405f8a923c142128ef280b300bc328803900b60202027c05508ca101c2e690fd019a0dfc336810b051e05dc05188390ca23ce479684f51f55010e01c805b0902009c1138e9d17ea10c2016c447005a00bc52084810c4e06dc8dc402d805a00bc14180271d3a120404680b101ba05dc1a6811e805b010c0bb81890302013c016834d01620be2027c0270862089a021c02f09020372020c373032100be020802f00b63f7423f803917ea3c24058821e805f00bc05880e2805f01440ee862b01c6006c22e8487008601ec1d984f301420e4c9018095017a01cc40e802f0cc21d8c027882b1062405c81e805f06d6148a027c26d222d010e04680e300360284315845d007203c408f81a9240601cc11c804301be169c0e8404380fa20740b8826d16560adc59640418112368c6d280410142006c6ce804301860162020c0891b4610a46d2403180fe02ec4154027809e0444013847f03020374013804f0222369487d882b202e0402013c04f0082369407f8041009e04440138d7d21f620ac80b8833103636942408d9f188230f404180fb08c21b04149862723ce238c04d80991ab635b40bb8179001634dc12e82f7069200c436e85d507150106013804f0166024402080fb08560d6c7ec409181220362020c027009e0104079808f1f0903ce020809188560242020c0fb0106120c360804104f2036421592d11fa215ec11240d9804e013c059c0f31f09010602781110212016c013804101663e04792807f047218ea059c42b0225009e059802701b23f62038c6511e75009e059804f022201c4084805b010603ec1b181151fba3d041788239004d0456079807081b3013c038805b17820442059c07101f6020c241845d01660d6c1428699057e0b1c169824d009e044408480c901b2047402080f31fce3fac135862513ee442a048c04f01223f82059c083009e032407d82b308ba120c06c807d05a602f408a82a1049a04b427384e9002e00645ea8117016604840928b1f1e9e10047fb80c702da2eda092ca810b6646f42da92470632031c3de816d034d048615084e7002e13a45ea80190566117424183e5093e2c7c2ad85b51115045e15084e7017a04b400b84e917aa00642418aff0d8224b41f28b1e822b03ec041804f01920acc089c04f1e7a2eb47f140b39fd63f947a185691fd101c60278da501fe03b46ad804f175a3692027c0fb01b2014408980b3009e35246d18d9d073a051c69b404f8036020c07d845d016632bc038824d01b2044c02884830192013c08a828d19be3c1c7e98fe91e7e051c2c68057168a3b54829812d0bb20ee416583cb08261e64342868b01c9045605980d901f6006c08980ed073a3b8479c81471d6101c605980d901f6044c038839d1fa23c140a38ed280e301447f0404f83da016c06c80fb003611740288041019208e40278071051a0804413807e80e3006c04180fb08ba02cc657824d00fa0364089807101920e4c1ce816d199e20746118247056e0b0407783370d9902ce06c80fb0106006c089848315fe117402880410192077407681d10c5601cc02185a7017a037c059881d01e2013e0278c7082270e6c050411181b23c1406c811302223b840028f0701da0532089c0d91a921944088c0d91e11020e06c80831e0a044c2128110822703640418d488223020c06c8ef2821f3f842128fa481ff00146d140838106181407f805b1b0d03fe020807f1056405c0418481110102ee47a9017090203fa041c041021e044c088847b00ce020c5fa8fdc8107036402080510106010c1be80bb084a3f62088c113021e036408880830836010a089c10f02263e9c0288fa51f3e0e740a38ec28227010490a812100a2045c0288041242a044c1ce84251fc1044e2128ed2821f043c07d80d900fa044c08a839b024336942128fe2822f368c1ce8d36822b032408e85011b0e3e9c08480511f4a3fbc2fe839d02d6))) (q (q (ReplayFast.packedGroup 6 0x4708409780023862049c0011c2d02460008e42811f0004716408d8002389a045c0011c4102260008dbc8107000470640818002382a03ec0011cb501de0008e3280e7000471a4071800238ea035c0011c89019e000814a80cb000472f4063800238f202fc0011c8d016e0008e5680b3000473040538002398a028c0011c45013e0008e1c809b0004688404b800238ba024c00118d501160008c6880830004633403d846a054c177403181ee48e41d440038002000a017c78f065a25640d5402d8392067c10e40298f4e11f42c38be0804f00045f6401d8002011c001401b8002395200ac0011cb100460008e5c801300043368002800b394c000c00100220014057811a800b023400080050036004400a838f103a023400080050036004400a846b001202bc5e8818f02ae016c09b82f8803700440048051015e087a008c00900a20004002808d016e380a004c009015e001470080090002001404680b71bf6380c058835b0141002600480010236038c10f8001011a07b400280148013004400480270002001408d81650269004600480af000a38040008005011a02dc7019203003500260c88005015e375a000c009015e0002004c005008a37340048dfd030213d4014802d1c063804311800105fe00c46eb8ded06c6378c0818cfa801300140228dcd005200b4701848118b6380462b80010a2a00446f1802f1bfe1a6c1498cfb2096002400e88391b9237b486282b30622196c0f38ddc805f00146eb8001000a00446f1845d090a00a40168e031c02304c1329043120e256c1698e04802300bc0028029005a380c70080111bae0fac2408623052619140f08265009500460028029005a380c01e8e05052600042cc80411b86014c0f6802f095e12d41f58485008a37342408e010c46316c62a8c5918ae02340248ddd0ee60a541348dc900f602fc49e81770342066c67d8119020e0c8402d804d10720a1c48388651192116c0f181e50022145c36a81c1174e21e41e6823a807b00140208dc3005e12b41f580451b9a00a40168e0309023804311804f1b921d2c01e404f89f24954648403d800a00a40168e03052638043b5869d008a373424086230a2a37740b983cf04d20a54483803d1b92405c821834924ea183c005809c805f00140228dcd005200b47018e01005e38143b5926f11e243d4027402f800a00a40168e031c0201640178dd680b300140208dc3005200b47018e01009237743b98cfb009a241c027c0111bfd013680b8005005200b48dc8e02809300043618599090a00140228dcd18b600a40168e031c02315c04683df009200246e440498a1a233c0a8893d19da3f0c0cd8321053e28d2020c0051bfe0fec28a80c909a612dc1f58001000a00a40168e0309023804311869b0b8616e4194876b1172381444b85990a321b0c60d402d800a01447004029800a00040208e03003610b49018dd718b6315c0228dcd01260e741978dc91c0a16340168435005237740778043062a370a016c0050082380c049839d1b9205e427c801b000200b462d8c570a721a444508dc31bba03bc021404581620002020c001000a189c0208dfd19f601140028dff19f601046fe866d000202c46e681d309ba0a8419940459bc6040c21e4041800a33ec0028dff052600040168481000a026441c887d18b6315c33686c108c214542128ded0856378c08b80ed0086375c31783f7072a2072016c00500b633ea000c001004f001407a40018156041401380eb0902000427c80b902f204cc42e883d0232063a000c00105f1009e0208226800301040828045020a010407584810a2a009c113825300020a4c31383eb005a063a013c041044e143408280eb09020a4c313818f0612016c01d8099107238dc0134045844e0a0c1bd818e805b016c04c883915b600b2020c0eb009a013c022887f02c609ec0458443020a012402c80bf02864adc1a481770081016607582b5001207a40eb805b03f90126082804510fe144402780eb0902012403181f505ba095402d83eb0c4e0f5a024c04510fe01340b1827b0116110c288804f05b202341df82e1019d01160828059009a03ac240805f0c461dcc033805b008a0a4c13481fd013202b441c8277218a21f459e864f24ea0aac8b6404580b2017c033804d017e016c0758623008a1dcc1b082d900ee038c0468049113214340d0819b24e60b84032404986c209a40fe818704ee2f440248b4c80cf03ac31180450ee60d8402682d900ee038c0468063017e0c0413788990a1a06840cd927300cb041c1ec406381d6002417c405f809e0ad202cc04f056a03ac0a78481052a0be2008c5c314490026004800d09020044004404f839609fc43f813b031e041402d80eb09020a4c04c883910b2277417c400989f2188c24083d705ae00244308ab68097146c8c8404596420dbc4744011802248b201ed12b04b100be025887b182500b601d8109004d00a60f082610696217c5d5402790fa211406980d1007a02d4007825d06920da40aa8142803b0a4c1ae926c800b0014016818e800b00b4002802f016235240228d9d188230f40138d2108c200a424082930c4e4bf41678f6704be099c6ad8d371ada01ec2868a9b0342066c467815105d6031c1908ff9067a0072022c00506b600be01480ff005b071c014c005004e03ac01480510036) (ReplayFast.packedGroup 6 0x46006802708c200041978f4d07f6014c2bd800d018e02241ce804d0072009c24383930c564c44000805508c2101c8ad84ad00fe20c405e903d008607cc29392b10f6e240404e400780fa0044002866d000d0046336800d003e0242006c03f001a00140008f45004d0036013804b00b6005402285150002009c0268007085600e4038800d012202c479a80e1011612b405c801a801b009c35d803921e620cc41590f504d61894213810d047e0f14008876300ba006c0a08076801713cc27a84f9076601ec049400180020014064804d00b6003400b800b0856009c24280130175003601380810076003400a80af084e0222006c00b01a60474084800d002e0004063839d003205b457840198016034c08e81090b1a1f140068001018e0e74192808902da2bcc3f480ca802f002c01386bb0019002e010800b00e2006c04084b70031002e00d8001000a001c0268027090e13d4068845d07f6000404080410092005c02d808b0076042405180a10052023c11c80c70112014c87d905306ce169c24e8833105e20c403b87c510e220a4434809500ea408c0438183001500a6013845d00ae03b48ad8015095a4bdc0448497191e01da010c0010009006601380b101160c0c0254017804e15ec2bf930300210006000804c801303040264001810a009c0048487007e117c57f80010c560e4c0e8801707560bcc28185050cc202f492b4017807e009c0048001090e0e4c0e8806b139e093422f80210032004420a915b236e14dc18d806705760eb2000c017000200fc0138b450ba2015c8ad8009090e2bfc022838c802f000400b80270012121c01f8021082a01ac02b915b236e14dc18d802b139e093422f849d0022019c16082bb0bf1005e01f8009004e121c1fd8028800300fc013806b0012121c22f801705ca000200bc017082e013c2f680190479005e00b806f080e46dc8cd85ed0825013e57f8415082e2f942f6838c8003009c22f803f07f6002403589cf049a4cc40c9848722b6005c20a84170bda491c00c84ed06360ab40688053061e41e454080890d760164196809f00020aec0728010800315ec0138009009a273c035845f02520e7c29683cb15d2188402f8001009e0144204809a800300e400080d680bf023404c8fdf06a6027202cc28907ce036c06a4053804e121c014c6bb0175002603e802900120222014c03f004e01ac02f807d00520d8c031808f0ad20052014c02700c63f84013845f00d601f402f80c9009a0004068811d09060d14041806500a602fc01487a7093a0d5a00fc01f004d00ce061804c8053009c22f80591fc20194029858700521e9c019809700e605644e590b317090326069808a80d7009c1cd800c80cf039485582ac80c7007c02fc0850099007e360800d00fa0134241803f01da02f45778aff068a0fa416285d30b9a0e5c82282a122c20c7426d91b722b6006400f805b0022023c11c80c8801b009c006804b815e0222006c00d004e012c1ad80148097009c02d807d0d3615a401f808f1e8a1e54040403f80b601342158070801b0014003c007009a00fc02f842b001a012c031806706c61094035400d81a6022c001804d00be10ac038845d090a013401f805f018e022401c807f106240f441990f5001a0b4c0478011168a16f4189405f8006013400380e30036017c029859901860362071c00d018e0224135807d001a1a743b58623009a031c3628088807f01f400680c701120edc0638089001a01f42b480c7001a00fc03e808904e217241f58623259a0ffc419882b21ea206c325864f0a36225c33c8932807f000c003803e817702ec24f403f80ba00fc02fc6c300a50176009801a807f036400d40138b320042005c00b002608dc19181f8802701741e9400780fa00340638089009a000c009805f01c6023c138803f00b6171411c8007037500fe024804109ea188c01c869b0162022c03f858110562bac4bd81c50ee21d9c1f883ef104600fa003c007132e241a071c0030a9e0d8c042c05b084a024202fc01300e100fe46382ae802711f4311803f106a43ca006c015002609f400186c1009a01f4063808900be016c23084f50a9e00e428a8085036601fc2c083a1105620bc57587f710521d8c006844f0cce4b4431785a713360f7c03881f700860474000896d0c3a01d2042c0b10115004e02d804d084a02440638089002a000c02f807d009a00e403b824507d6099c04280710026189c419881b04ae0a8426e80b10112013401c8085105623d423e84f50a2a1b04577857b097a154425686771e6a05d44d440df84be2ab202fc015009a037c02f80c1884a016a02fc06b0182017a06fc40d009a016c060801a81bb0cb40ac8783064e031492687a2813f027c1af404d831e02a402640cd8152000a060c42b00e2031c28a80bd0122000c27f824d0542139c2428aff08ca034c360811700aa0dfc021840723e6033427b80c102e2269c30c89ac81b302ec5fb40d3814e03460588026819f084c3b5817e819b118436083f68197042482940c98d422efc5dd87c71779031e0578026818710ac02d4009815e002205fc69b0d3a014a05dc45d00e102e657191ae816f0e342318631071102ce08d846d050502b6431819481570d240a240a38b0249a40bd88568003000426040a18002385204ec0011c35026e0008e248133)) (q (ReplayFast.packedGroup 5 0x188487e886300da141c00d8007002a21fc01082d9009a004414d80b71ffe05dc00b821b03460b9c16d822d0072002c0f781091066100c87a88710af60f8c2d7805702dd005e0008005002e1a640368011053612440048463091a0e24319800705b2218c05b862121fa141c00d801510fe008402685ab023a45143b189d70f3640b400f8b43006e0c24012828920d1005e0028001004201b4008829b09220024231848d0712001c16c8863016e006c093804d0b56005c0ec8039007600f200bc001000a01b4008829b0922001c16c8863091a002423183890c661884283801b002a21fc01085ab228a1e6c01b83f901e9005600080a5002a001c07a40158002029c003830d0002004414d8007008e0084026806d201212440bb802b002a00a4774800105b20a6c2498863002e01b42488123027a0b42014c007004216a408e802902090056030803902a201fc4188869207a00bc00a82d4805f0184017902304360a646f58218805f08b41288deb048100ae008815900020014283829b00da124443180070926008416c85ab1166094c23180b70a8900a601080070426001c1848aed004b161c14140098012001c1418001000e0084030804d0006046c06784f508a60092010c0010036001c01080030d720a6c02380d30012013415a828301ea041408d833509ea00e48798535106620ac575887f10e21d8c1ef82070c4a08fc0ce90090446075436483e304ea0642010c0070006034c0038105000a0004249850700524b74318846301a6001c87e811d05b21ae414d8351016e005c0528047004215ec004804d0612009c01584f106da0374193828910fe002c89d91170f0e20c458a886903860f2c1b882c916ee2c1a015c00100da40240cb8177005e002c0df9097222d00a60038ee88043001c0108ee8804f001c00d80f480430014000800705b2004435c829b06a2124c00b80470036141c0698009009a43f423180b7228a4b7408e85470a8a1d8c3c38621227621fc19380c509e201b4804819702ee04e400f830901ea0014003887f05b201340059117106221a40de83cb00422d0402b8321006a080c164402198f20a2458480ab160d007e17a82d5060e069401c81ef079220cc0b490f50779006e052800080331104026401780020c3c18d819900d1005681182cc802705fc0014011819a0002004c001001201b4006c0070619002e133887e80130004248829b0199001e0548000800b01e4000c0090066001400080271e8a01c2002c03f000a034400680070c56009c23084870022002c0638089009a00e41c99311000201541fd915b00a612b42bd85a701be02f41d787790085) (q (ReplayFast.packedGroup 3 0x405380070006000403680130a9e001c0138011009a00e4004829b11663ffc12980fd020a07542cf807f001e20cc4388005032209c4005400580020014003801309f60a6c0368fff02ee009c008910d044e015402680390b3e02d4431848d0a9e0b64135800d10fe0bac01180e9095a02ca009c00700120be2008c0010152004a006c027009a178c879400ba0760132004c04d000e006c004800b02be10ac0ad400b8012001c00a887f0042049c026803901a6094c00c807f106221a4005842b000205dc0d1818b0059002e00080070022002414d90090845002600080a7001a001c00e800500020024231848d0712) (ReplayFast.packedGroup 2 0x380030002009c008804d0072004c03f882b202a20cc40d887121ea001c00480ad000a0b64249829b033a0a0c036900900620754312826b10fe0f8c0c88231048649041ed8701232a28d2004cba3000100160138011009a00e400984fb000a0fb423b860c800b0014003819c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30535 : (runProg 6 (evenMask 217) (s30535,get4 s30535 0) p30535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h21 h24 h36 h38 h44 h68 h72 h85 h88 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3305,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,Z4314,Z909,Z909⟩,⟨Z1758,Z5661,Z1758,Z1758⟩,⟨Z2652,(R (R Z7019 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3524,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1138,Z4538,Z1138,Z1138⟩,⟨(R u37 Z1974 37),(R (R Z6323 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2829,Z7248,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z554 91),Z3763,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1371 27),Z4948,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2304 101),(R Z6728 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),(R (R Z7468 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z733,(R Z4131 u14 14),Z733,Z733⟩,⟨Z1529,(R Z5175 u14 14),Z1529,Z1529⟩,⟨Z2439,(R (R Z6844 u68 68) u116 116),Z2439,Z2439⟩,⟨Z3193,(R (R (R Z7750 u44 44) u108 108) u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3339,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z945 27),Z4358,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z1824 36),Z5863,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2700,(R (R Z7075 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u72 Z335 72),Z3593,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u88 Z1228 88),Z4656,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u57 Z2067 57),(R (R Z6544 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2864,(R (R Z7275 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3839,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1393 91),Z5036,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R (R Z6757 u44 44) u68 68) u108 108),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7522,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z766,(R Z4168 u14 14),Z766,Z766⟩,⟨Z1549,Z5323,Z1549,Z1549⟩,⟨Z2477,(R (R (R (R Z6865 u44 44) u68 68) u108 108) u116 116),Z2477,Z2477⟩,⟨Z3209,(R (R Z7777 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3390,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1015 u24 24),Z4418,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1890 101),(R (R (R Z6004 u44 44) u68 68) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2764,Z7134,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),Z3639,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4696,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R Z2143 u44 44),(R Z6614 u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u88 Z2901 88),Z7362,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨Z668,Z3881,Z668,Z668⟩,⟨(R u91 Z1428 91),(R Z5090 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2375,(R Z6779 u68 68),Z2375,Z2375⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7550 u44 44) u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4206,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1591 91),Z5420,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2551,Z6909,Z2551,Z2551⟩,⟨Z3262,(R Z7804 u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3449,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1100 21),Z4498,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1934 101),Z6098,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2800,(R Z7168 u116 116),Z2800,Z2800⟩⟩,⟨⟨Z504,Z3715,Z504,Z504⟩,⟨Z1329,Z4732,Z1329,Z1329⟩,⟨(R Z2194 u44 44),(R (R Z6646 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2935 121),(R (R Z7404 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z713,Z4078,Z713,Z713⟩,⟨Z1500,(R Z5134 u14 14),Z1500,Z1500⟩,⟨Z2414,(R (R Z6802 u68 68) u116 116),Z2414,Z2414⟩,⟨Z3155,(R (R Z7717 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4270,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1648,Z5493,Z1648,Z1648⟩,⟨(R Z2591 u116 116),Z6993,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3278,(R (R (R Z7827 u44 44) u108 108) u116 116),Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3312,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z4324,Z924,Z924⟩,⟨(R Z1762 u100 100),Z5734,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2656,Z7045,Z2656,Z2656⟩⟩,⟨⟨(R u72 Z287 72),Z3564,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1146 u85 85),Z4546,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1995 101),Z6364,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2841,Z7254,Z2841,Z2841⟩⟩,⟨⟨Z576,Z3811,Z576,Z576⟩,⟨(R u91 Z1378 91),Z4954,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R Z6734 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),(R (R Z7472 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z739,(R Z4142 u14 14),Z739,Z739⟩,⟨Z1534,(R Z5180 u14 14),Z1534,Z1534⟩,⟨Z2449,(R Z6850 u68 68),Z2449,Z2449⟩,⟨Z3197,(R Z7755 u116 116),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z977 91),Z4366,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1831 36),Z5872,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7085,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3603,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1232 88),Z4662,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2106 121),Z6564,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2871,(R Z7287 u116 116),Z2871,Z2871⟩⟩,⟨⟨Z630,Z3858,Z630,Z630⟩,⟨(R u27 Z1398 27),Z5053,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2356,(R Z6761 u68 68),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7528,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z772,(R Z4175 u14 14),Z772,Z772⟩,⟨(R u27 Z1554 27),Z5338,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2485,(R (R Z6870 u68 68) u116 116),Z2485,Z2485⟩,⟨Z3233,(R (R Z7781 u44 44) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1044 21),Z4444,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1894 101),(R Z6020 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2774 u38 38),(R (R Z7145 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨(R u88 Z1249 88),Z4708,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2160,Z6622,Z2160,Z2160⟩,⟨(R u57 Z2917 57),Z7372,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z699,Z3899,Z699,Z699⟩,⟨Z1447,(R Z5098 u14 14),Z1447,Z1447⟩,⟨Z2379,(R (R (R Z6786 u44 44) u68 68) u108 108),Z2379,Z2379⟩,⟨(R u57 Z3112 57),Z7691,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z810,Z4230,Z810,Z810⟩,⟨(R u91 Z1598 91),Z5431,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,(R (R Z6925 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3266,(R Z7812 u116 116),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3472,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1104 21),Z4506,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1939 101),(R (R Z6142 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2804,Z7185,Z2804,Z2804⟩⟩,⟨⟨Z509,Z3742,Z509,Z509⟩,⟨Z1347,(R Z4908 u14 14),Z1347,Z1347⟩,⟨Z2214,(R (R Z6651 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u121 Z2940 121),Z7441,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z717,Z4100,Z717,Z717⟩,⟨Z1505,(R Z5141 u14 14),Z1505,Z1505⟩,⟨Z2418,(R Z6829 u68 68),Z2418,Z2418⟩,⟨Z3170,(R (R Z7734 u44 44) u108 108),Z3170,Z3170⟩⟩,⟨⟨(R u65 Z866 65),Z4286,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1659,Z5519,Z1659,Z1659⟩,⟨Z2600,Z6998,Z2600,Z2600⟩,⟨Z3282,(R (R Z7831 u44 44) u108 108),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3316,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,Z4338,Z932,Z932⟩,⟨Z1791,Z5748,Z1791,Z1791⟩,⟨Z2660,Z7052,Z2660,Z2660⟩⟩,⟨⟨Z318,Z3570,Z318,Z318⟩,⟨(R u21 Z1162 21),Z4600,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1999 101),Z6390,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2854,Z7266,Z2854,Z2854⟩⟩,⟨⟨(R Z589 u44 44),Z3820,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1382 91),Z4962,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z6741 u44 44) u68 68) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),Z7481,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z751,(R Z4148 u14 14),Z751,Z751⟩,⟨Z1540,(R Z5190 u14 14),Z1540,Z1540⟩,⟨(R Z2460 u44 44),(R Z6855 u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3201,Z7760,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4394,Z985,Z985⟩,⟨(R u37 Z1878 37),(R Z5986 u68 68),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),Z7118,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3616,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u88 Z1236 88),Z4670,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2124,Z6572,Z2124,Z2124⟩,⟨Z2887,(R (R Z7313 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z3862,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u27 Z1402 27),(R Z5080 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2362,(R Z6769 u68 68),Z2362,Z2362⟩,⟨Z3052,Z7540,Z3052,Z3052⟩⟩,⟨⟨Z776,(R Z4182 u14 14),Z776,Z776⟩,⟨(R u27 Z1564 27),Z5403,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2497 57),(R Z6877 u68 68),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3240,Z7789,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1053 21),Z4464,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1898 101),Z6062,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2779 u38 38),Z7151,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z481 u14 14),Z3670,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4716,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2164 u108 108),(R (R Z6634 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2926 57),(R (R Z7378 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z703,(R Z4050 u14 14),Z703,Z703⟩,⟨Z1470,(R Z5113 u14 14),Z1470,Z1470⟩,⟨Z2403,(R Z6791 u68 68),Z2403,Z2403⟩,⟨(R u121 Z3136 121),(R (R Z7698 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z816,Z4250,Z816,Z816⟩,⟨(R Z1627 u24 24),Z5443,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2577,Z6943,Z2577,Z2577⟩,⟨Z3270,(R (R (R Z7819 u44 44) u108 108) u116 116),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z4518,Z1114,Z1114⟩,⟨(R u37 Z1960 37),(R (R Z6205 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2810,Z7199,Z2810,Z2810⟩⟩,⟨⟨(R u27 Z518 27),Z3747,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1353,(R Z4917 u14 14),Z1353,Z1353⟩,⟨(R Z2221 u108 108),(R Z6715 u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2944 121),Z7450,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z721,Z4114,Z721,Z721⟩,⟨Z1513,(R Z5145 u14 14),Z1513,Z1513⟩,⟨Z2427,(R Z6834 u68 68),Z2427,Z2427⟩,⟨Z3175,Z7738,Z3175,Z3175⟩⟩,⟨⟨Z894,Z4296,Z894,Z894⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5578,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2641 u116 116),(R (R Z7009 u44 44) u108 108),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3291,Z7848,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z4348,Z936,Z936⟩,⟨Z1817,Z5752,Z1817,Z1817⟩,⟨(R u36 Z2664 36),(R Z7064 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3578,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u88 Z1182 88),Z4636,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6536,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2859,Z7271,Z2859,Z2859⟩⟩,⟨⟨Z603,Z3832,Z603,Z603⟩,⟨(R u91 Z1387 91),Z4976,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2332,(R Z6753 u68 68),Z2332,Z2332⟩,⟨(R u121 Z2980 121),Z7488,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z761,(R Z4162 u14 14),Z761,Z761⟩,⟨Z1545,Z5313,Z1545,Z1545⟩,⟨Z2469,(R Z6860 u68 68),Z2469,Z2469⟩,⟨Z3205,Z7770,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z4410,Z1005,Z1005⟩,⟨(R u37 Z1883 37),(R Z6000 u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2755,Z7129,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z411 1),Z3632,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 Z1240 88),Z4680,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2136,(R (R Z6601 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u88 Z2894 88),Z7354,(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z647,Z3868,Z647,Z647⟩,⟨(R u91 Z1423 91),(R Z5084 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,(R Z6774 u68 68),Z2368,Z2368⟩,⟨Z3091,(R (R Z7546 u44 44) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z787,Z4190,Z787,Z787⟩,⟨(R u91 Z1580 91),Z5409,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R Z6881 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3257,(R (R Z7800 u44 44) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4478,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1903 101),(R (R Z6075 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2790,(R (R Z7155 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z491,Z3696,Z491,Z491⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4724,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2168,(R (R (R Z6638 u44 44) u108 108) u116 116),Z2168,Z2168⟩,⟨(R u121 Z2931 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z707,Z4062,Z707,Z707⟩,⟨(R Z1495 u85 85),(R Z5123 u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2408,(R Z6798 u68 68),Z2408,Z2408⟩,⟨(R u121 Z3143 121),(R (R Z7713 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u72 Z820 72),Z4260,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u88 Z1641 88),Z5462,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2587,Z6956,Z2587,Z2587⟩,⟨Z3274,(R (R (R Z7823 u44 44) u108 108) u116 116),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3515,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1134 88),Z4528,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1970 37),(R (R Z6268 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2816,Z7212,Z2816,Z2816⟩⟩,⟨⟨(R u91 Z541 91),Z3754,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1357,Z4941,Z1357,Z1357⟩,⟨(R u37 Z2285 37),(R Z6723 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2948 57),Z7463,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z726,(R Z4124 u14 14),Z726,Z726⟩,⟨(R Z1524 u14 14),(R Z5168 u14 14),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2434,(R Z6839 u68 68),Z2434,Z2434⟩,⟨Z3186,(R Z7744 u116 116),Z3186,Z3186⟩⟩,⟨⟨Z904,Z4304,Z904,Z904⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5596,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2648,Z7015,Z2648,Z2648⟩,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3306,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z916,Z4316,Z916,Z916⟩,⟨(R Z1759 u100 100),Z5719,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u36 Z2653 36),(R (R Z7020 u44 44) u108 108),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z3525,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1139,Z4540,Z1139,Z1139⟩,⟨(R u101 Z1985 101),(R (R Z6324 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2830,(R (R Z7250 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z557 91),Z3780,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1372 27),Z4949,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2307 101),(R Z6729 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),(R (R Z7469 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z734,(R Z4134 u14 14),Z734,Z734⟩,⟨Z1531,(R Z5176 u14 14),Z1531,Z1531⟩,⟨Z2443,(R Z6845 u68 68),Z2443,Z2443⟩,⟨Z3194,(R (R Z7751 u44 44) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z947 27),Z4360,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u36 Z1825 36),Z5869,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u37 Z2703 37),(R Z7078 u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z352,Z3596,Z352,Z352⟩,⟨(R u88 Z1229 88),Z4658,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u121 Z2093 121),(R Z6554 u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2865,(R (R Z7276 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3840,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u27 Z1395 27),Z5038,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z6758 u68 68),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7523,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z768,(R Z4170 u14 14),Z768,Z768⟩,⟨Z1550,Z5324,Z1550,Z1550⟩,⟨Z2481,(R (R (R Z6866 u44 44) u68 68) u108 108),Z2481,Z2481⟩,⟨Z3210,(R (R (R Z7778 u44 44) u108 108) u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1016 88),Z4420,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1891 101),(R (R Z6014 u68 68) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2766,(R (R Z7138 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z443 65),Z3641,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u88 Z1245 88),Z4700,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2148,(R Z6615 u116 116),Z2148,Z2148⟩,⟨(R u88 Z2905 88),(R (R Z7363 u44 44) u108 108),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨Z669,Z3883,Z669,Z669⟩,⟨(R u91 Z1429 91),(R Z5091 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,(R Z6782 u68 68),Z2376,Z2376⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7551 u44 44) u108 108),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4210,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u91 Z1592 91),Z5424,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2553,(R (R Z6910 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3263,Z7807,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1101 21),Z4500,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1936 101),Z6130,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2801,(R Z7169 u116 116),Z2801,Z2801⟩⟩,⟨⟨Z506,Z3719,Z506,Z506⟩,⟨Z1330,(R Z4905 u14 14),Z1330,Z1330⟩,⟨(R Z2195 u44 44),(R (R Z6647 u44 44) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2937 121),Z7408,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z714,Z4080,Z714,Z714⟩,⟨Z1501,(R Z5135 u14 14),Z1501,Z1501⟩,⟨Z2415,(R Z6803 u68 68),Z2415,Z2415⟩,⟨Z3158,Z7724,Z3158,Z3158⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4272,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u88 Z1650 88),Z5494,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2592,(R (R Z6994 u44 44) u108 108),Z2592,Z2592⟩,⟨Z3279,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3313,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,Z4326,Z927,Z927⟩,⟨Z1763,Z5735,Z1763,Z1763⟩,⟨(R u36 Z2657 36),(R (R Z7046 u44 44) u108 108),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z298,Z3566,Z298,Z298⟩,⟨Z1148,Z4548,Z1148,Z1148⟩,⟨(R u101 Z1996 101),Z6370,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2843,(R (R Z7258 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z582,Z3814,Z582,Z582⟩,⟨(R u91 Z1379 91),Z4955,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R Z6737 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z742,(R Z4144 u14 14),Z742,Z742⟩,⟨Z1537,(R Z5183 u14 14),Z1537,Z1537⟩,⟨Z2450,(R Z6851 u68 68),Z2450,Z2450⟩,⟨Z3198,Z7756,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z979 91),Z4368,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1834 36),(R Z5954 u68 68),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u101 Z2729 101),Z7087,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3613,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4664,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2112,Z6569,Z2112,Z2112⟩,⟨Z2873,(R (R Z7300 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨Z631,Z3859,Z631,Z631⟩,⟨(R u27 Z1399 27),(R Z5057 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2358,(R Z6762 u68 68),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7531,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z773,(R Z4176 u14 14),Z773,Z773⟩,⟨(R u27 Z1558 27),Z5364,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2486 u108 108),(R (R Z6874 u68 68) u116 116),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3234,Z7782,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3420,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1046 21),Z4448,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1895 101),(R Z6026 u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2776 u38 38),Z7146,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4710,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2161,Z6626,Z2161,Z2161⟩,⟨(R u57 Z2918 57),(R Z7373 u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z700,(R Z3903 u14 14),Z700,Z700⟩,⟨(R u21 Z1455 21),(R Z5099 u14 14),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2380,(R Z6788 u68 68),Z2380,Z2380⟩,⟨(R u57 Z3118 57),(R Z7693 u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u72 Z811 72),Z4238,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨Z2565,Z6938,Z2565,Z2565⟩,⟨Z3267,(R Z7814 u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1105 21),Z4508,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1940 101),(R (R Z6143 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2805,Z7194,Z2805,Z2805⟩⟩,⟨⟨Z510,Z3743,Z510,Z510⟩,⟨Z1350,(R Z4910 u14 14),Z1350,Z1350⟩,⟨(R Z2217 u108 108),(R Z6690 u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2941 121),Z7445,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z718,Z4106,Z718,Z718⟩,⟨Z1507,(R Z5142 u14 14),Z1507,Z1507⟩,⟨Z2420,(R Z6830 u68 68),Z2420,Z2420⟩,⟨Z3172,Z7735,Z3172,Z3172⟩⟩,⟨⟨(R Z878 u85 85),Z4288,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5530,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2618,Z7001,Z2618,Z2618⟩,⟨Z3283,(R (R Z7832 u44 44) u108 108),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,Z4342,Z933,Z933⟩,⟨(R Z1812 u100 100),Z5749,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2661 36),Z7060,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z320,Z3572,Z320,Z320⟩,⟨(R u21 Z1164 21),Z4608,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2000 101),Z6494,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2855,Z7267,Z2855,Z2855⟩⟩,⟨⟨(R Z590 u44 44),Z3823,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1383 91),Z4963,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,(R (R Z6744 u68 68) u116 116),Z2325,Z2325⟩,⟨(R u121 Z2977 121),Z7482,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z753,(R Z4154 u14 14),Z753,Z753⟩,⟨Z1542,(R Z5191 u14 14),Z1542,Z1542⟩,⟨Z2463,(R (R (R Z6856 u44 44) u68 68) u108 108),Z2463,Z2463⟩,⟨Z3202,(R Z7763 u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4396,Z989,Z989⟩,⟨(R u37 Z1879 37),(R Z5990 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R (R Z7121 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 (R Z401 u68 68) 72),Z3618,(R u72 (R Z401 u68 68) 72),(R u72 (R Z401 u68 68) 72)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4672,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2126,(R (R Z6574 u44 44) u108 108),Z2126,Z2126⟩,⟨Z2888,Z7343,Z2888,Z2888⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z3863,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u27 Z1403 27),(R Z5081 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2365,(R Z6770 u68 68),Z2365,Z2365⟩,⟨(R Z3075 u44 44),Z7541,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z777,(R Z4184 u14 14),Z777,Z777⟩,⟨(R u27 Z1565 27),Z5404,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),(R (R Z6878 u68 68) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3245,(R (R Z7797 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1057 21),Z4468,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1899 101),Z6070,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2781,(R (R Z7152 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R Z482 u14 14),Z3689,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4718,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2165 u108 108),(R (R Z6635 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2928 57),(R (R (R Z7379 u44 44) u108 108) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z704,(R Z4052 u14 14),Z704,Z704⟩,⟨Z1476,(R Z5115 u14 14),Z1476,Z1476⟩,⟨Z2404,(R Z6795 u68 68),Z2404,Z2404⟩,⟨(R u121 Z3137 121),Z7702,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u72 Z817 72),Z4254,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1628 u24 24),Z5447,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2584,Z6949,Z2584,Z2584⟩,⟨Z3271,(R (R Z7820 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3496,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1115,Z4520,Z1115,Z1115⟩,⟨(R u37 Z1961 37),(R (R Z6206 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2811,Z7205,Z2811,Z2811⟩⟩,⟨⟨(R u27 Z520 27),Z3749,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1354,(R Z4918 u14 14),Z1354,Z1354⟩,⟨Z2276,(R Z6716 u68 68),Z2276,Z2276⟩,⟨(R u121 Z2945 121),(R (R Z7454 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z722,Z4116,Z722,Z722⟩,⟨Z1515,(R Z5147 u14 14),Z1515,Z1515⟩,⟨Z2429,(R (R Z6835 u68 68) u116 116),Z2429,Z2429⟩,⟨Z3178,(R (R Z7741 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z896,Z4298,Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5580,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2642 u116 116),Z7011,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z938 27),Z4352,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u36 Z1819 36),Z5798,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2665,Z7067,Z2665,Z2665⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3579,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u88 Z1184 88),Z4642,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u72 Z2046 72),Z6538,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2860,(R (R Z7272 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z612 u68 68),Z3833,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1388 91),Z4979,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2335,(R Z6754 u68 68),Z2335,Z2335⟩,⟨(R u121 Z2981 121),Z7512,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z763,(R Z4163 u14 14),Z763,Z763⟩,⟨Z1546,Z5316,Z1546,Z1546⟩,⟨Z2471,(R Z6862 u68 68),Z2471,Z2471⟩,⟨Z3206,Z7771,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1011 u24 24),Z4412,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1885 37),(R (R (R Z6001 u44 44) u68 68) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,(R (R Z7130 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z417 1),Z3633,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4684,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z2138 u44 44),(R (R Z6602 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u88 Z2895 88),(R (R Z7355 u44 44) u108 108),(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z648,Z3874,Z648,Z648⟩,⟨(R u91 Z1424 91),(R Z5085 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2369,(R (R Z6775 u68 68) u116 116),Z2369,Z2369⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7547 u44 44) u108 108),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z796,Z4194,Z796,Z796⟩,⟨(R u91 Z1585 91),Z5412,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z6893,Z2537,Z2537⟩,⟨Z3258,(R (R Z7801 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3445,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4486,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1904 101),(R (R Z6076 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2793,(R (R Z7156 u44 44) u108 108),Z2793,Z2793⟩⟩,⟨⟨Z495,Z3707,Z495,Z495⟩,⟨Z1307,Z4726,Z1307,Z1307⟩,⟨(R Z2169 u108 108),(R (R (R Z6639 u44 44) u108 108) u116 116),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2932 121),(R Z7392 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z709,Z4066,Z709,Z709⟩,⟨Z1496,(R Z5124 u14 14),Z1496,Z1496⟩,⟨Z2409,(R (R (R Z6799 u44 44) u68 68) u108 108),Z2409,Z2409⟩,⟨(R u121 Z3144 121),(R (R (R Z7714 u44 44) u108 108) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u72 Z821 72),Z4264,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u88 Z1643 88),Z5488,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2588 u116 116),Z6982,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3275,(R (R Z7824 u44 44) u108 108),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3517,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1135 88),Z4530,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z1971 37),Z6318,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2821,Z7238,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z544 91),Z3756,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1358,Z4945,Z1358,Z1358⟩,⟨(R u37 Z2291 37),(R (R (R Z6724 u44 44) u68 68) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2949 57),(R Z7464 u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z728,(R Z4126 u14 14),Z728,Z728⟩,⟨(R Z1525 u14 14),(R Z5172 u14 14),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2435,(R Z6840 u68 68),Z2435,Z2435⟩,⟨Z3187,Z7745,Z3187,Z3187⟩⟩,⟨⟨Z905,Z4306,Z905,Z905⟩,⟨Z1712,Z5599,Z1712,Z1712⟩,⟨Z2649,(R (R Z7016 u44 44) u108 108),Z2649,Z2649⟩,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3310,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z920,Z4320,Z920,Z920⟩,⟨(R Z1760 u100 100),Z5722,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2654,(R (R Z7021 u44 44) u108 108),Z2654,Z2654⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3539,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1140,Z4542,Z1140,Z1140⟩,⟨(R u101 Z1986 101),Z6358,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2833,Z7251,Z2833,Z2833⟩⟩,⟨⟨Z565,Z3789,Z565,Z565⟩,⟨(R u27 Z1374 27),Z4951,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2310 101),(R Z6731 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2954 57),(R (R (R Z7470 u44 44) u108 108) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z735,(R Z4138 u14 14),Z735,Z735⟩,⟨Z1532,(R Z5177 u14 14),Z1532,Z1532⟩,⟨Z2444,(R Z6847 u68 68),Z2444,Z2444⟩,⟨Z3195,(R (R Z7752 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z4362,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1828 36),Z5870,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7079,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3598,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4659,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u121 Z2096 121),(R Z6556 u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2867,(R (R Z7277 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3841,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u27 Z1396 27),Z5039,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z6759 u68 68),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7524 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z770,(R Z4172 u14 14),Z770,Z770⟩,⟨Z1551,Z5326,Z1551,Z1551⟩,⟨(R Z2483 u108 108),(R (R (R Z6867 u44 44) u68 68) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3211,(R (R Z7779 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1026 88),Z4428,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1892 101),(R (R Z6016 u68 68) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2768,Z7140,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z450 65),Z3642,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4702,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2150,(R Z6616 u116 116),Z2150,Z2150⟩,⟨(R Z2906 u116 116),(R Z7366 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z670,Z3886,Z670,Z670⟩,⟨(R u91 Z1430 91),(R Z5093 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2377,(R Z6783 u68 68),Z2377,Z2377⟩,⟨Z3105,(R Z7561 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z805 72),Z4222,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1596 91),Z5428,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2554,Z6914,Z2554,Z2554⟩,⟨Z3264,(R Z7808 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3469,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1102 21),Z4502,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1937 101),Z6138,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2802,Z7178,Z2802,Z2802⟩⟩,⟨⟨Z507,Z3722,Z507,Z507⟩,⟨Z1331,(R Z4906 u14 14),Z1331,Z1331⟩,⟨Z2196,(R (R Z6648 u44 44) u108 108),Z2196,Z2196⟩,⟨(R u121 Z2938 121),Z7434,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z715,Z4094,Z715,Z715⟩,⟨Z1502,(R Z5139 u14 14),Z1502,Z1502⟩,⟨Z2416,(R Z6804 u68 68),Z2416,Z2416⟩,⟨Z3160,(R Z7727 u116 116),Z3160,Z3160⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4280,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u88 Z1652 88),Z5496,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2593 u116 116),Z6995,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3280,(R (R (R Z7829 u44 44) u108 108) u116 116),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3314,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,Z4328,Z930,Z930⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨Z2658,(R Z7049 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z300,Z3568,Z300,Z300⟩,⟨(R u21 Z1160 21),Z4550,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1997 101),(R (R Z6375 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2845,(R Z7261 u116 116),Z2845,Z2845⟩⟩,⟨⟨(R Z587 u44 44),Z3816,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1380 91),Z4959,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R Z6738 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2974 121),Z7474,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z744,(R Z4146 u14 14),Z744,Z744⟩,⟨Z1538,(R Z5184 u14 14),Z1538,Z1538⟩,⟨Z2451,(R (R Z6852 u68 68) u116 116),Z2451,Z2451⟩,⟨Z3199,Z7757,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z980 91),Z4374,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1837 36),(R Z5958 u68 68),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u101 Z2732 101),(R (R Z7088 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z394 72),Z3614,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u88 Z1234 88),Z4666,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2117,Z6570,Z2117,Z2117⟩,⟨Z2876,Z7310,Z2876,Z2876⟩⟩,⟨⟨Z634,Z3860,Z634,Z634⟩,⟨(R u27 Z1400 27),(R Z5058 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2359,(R Z6765 u68 68),Z2359,Z2359⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7532 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z774,(R Z4178 u14 14),Z774,Z774⟩,⟨(R u27 Z1559 27),Z5366,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2487 u108 108),(R Z6875 u68 68),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3237,(R Z7783 u116 116),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1047 21),Z4456,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1896 101),Z6030,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2777 u38 38),Z7147,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z475,Z3666,Z475,Z475⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4712,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2162,(R (R Z6630 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u57 Z2921 57),Z7374,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z701,Z3911,Z701,Z701⟩,⟨(R u21 Z1461 21),(R Z5100 u14 14),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2381,(R (R Z6789 u68 68) u116 116),Z2381,Z2381⟩,⟨(R u57 Z3123 57),Z7694,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u72 Z812 72),Z4242,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1618,Z5436,Z1618,Z1618⟩,⟨Z2573,(R (R Z6939 u44 44) u108 108),Z2573,Z2573⟩,⟨Z3268,Z7816,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,Z4510,Z1112,Z1112⟩,⟨(R u101 Z1941 101),(R Z6154 u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2806,(R (R Z7195 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z511,Z3745,Z511,Z511⟩,⟨Z1351,(R Z4914 u14 14),Z1351,Z1351⟩,⟨(R Z2219 u108 108),(R Z6694 u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z7446 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z719,Z4107,Z719,Z719⟩,⟨Z1509,(R Z5143 u14 14),Z1509,Z1509⟩,⟨Z2421,(R (R (R Z6832 u44 44) u68 68) u108 108),Z2421,Z2421⟩,⟨Z3173,Z7736,Z3173,Z3173⟩⟩,⟨⟨Z883,Z4290,Z883,Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5535,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,(R (R Z7002 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3284,(R Z7833 u116 116),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z4343,Z934,Z934⟩,⟨(R Z1813 u100 100),Z5750,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2662,(R (R Z7061 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3574,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1173 u24 24),Z4616,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2011,(R (R Z6506 u44 44) u108 108),Z2011,Z2011⟩,⟨Z2856,(R Z7268 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R Z591 u44 44),Z3824,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1384 91),Z4964,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,(R Z6749 u68 68),Z2329,Z2329⟩,⟨(R u121 Z2978 121),(R Z7483 u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z754,(R Z4156 u14 14),Z754,Z754⟩,⟨Z1543,(R Z5192 u14 14),Z1543,Z1543⟩,⟨Z2464,(R Z6858 u68 68),Z2464,Z2464⟩,⟨Z3203,(R Z7764 u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z4406,Z999,Z999⟩,⟨(R u37 Z1880 37),(R Z5998 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2748 u85 85),(R Z7124 u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z406,Z3619,Z406,Z406⟩,⟨(R u88 Z1238 88),Z4676,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2134,(R (R Z6576 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u88 Z2889 88),(R (R Z7346 u44 44) u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z3864,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u91 Z1421 91),(R Z5082 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2366,(R Z6771 u68 68),Z2366,Z2366⟩,⟨(R Z3076 u44 44),(R Z7542 u116 116),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z783,(R Z4186 u14 14),Z783,Z783⟩,⟨(R u27 Z1566 27),Z5405,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),(R (R Z6879 u68 68) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3247,(R (R Z7798 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4470,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R (R Z6073 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2784,(R (R Z7153 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R Z484 u14 14),Z3690,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4720,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2166 u108 108),(R (R Z6636 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7380 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,Z4054,Z705,Z705⟩,⟨Z1483,(R Z5116 u14 14),Z1483,Z1483⟩,⟨Z2405,(R Z6796 u68 68),Z2405,Z2405⟩,⟨(R u121 Z3138 121),(R (R Z7705 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u72 Z818 72),Z4256,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1629,Z5452,Z1629,Z1629⟩,⟨Z2585,Z6951,Z2585,Z2585⟩,⟨Z3272,(R (R Z7821 u44 44) u108 108),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3510,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1132 88),Z4522,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1962 37),(R (R Z6207 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2813,Z7207,Z2813,Z2813⟩⟩,⟨⟨(R u27 Z522 27),Z3750,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1355,Z4937,Z1355,Z1355⟩,⟨(R u37 Z2278 37),(R Z6720 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2946,(R (R Z7461 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z723,Z4118,Z723,Z723⟩,⟨Z1518,(R Z5158 u14 14),Z1518,Z1518⟩,⟨Z2430,(R Z6836 u68 68),Z2430,Z2430⟩,⟨Z3180,Z7742,Z3180,Z3180⟩⟩,⟨⟨Z898,Z4300,Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5584,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2644 u116 116),(R Z7012 u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z4355,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1821 36),Z5854,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2666 36),Z7068,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z326 u5 5),Z3589,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1194,Z4646,Z1194,Z1194⟩,⟨(R u72 Z2057 72),(R (R Z6542 u44 44) u108 108),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2861,(R (R Z7273 u44 44) u108 108),Z2861,Z2861⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3835,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1390 91),Z4984,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R Z6755 u68 68),Z2341,Z2341⟩,⟨(R u121 Z2982 121),(R (R Z7515 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z764,(R Z4164 u14 14),Z764,Z764⟩,⟨Z1547,Z5320,Z1547,Z1547⟩,⟨Z2475,(R (R (R Z6863 u44 44) u68 68) u108 108),Z2475,Z2475⟩,⟨Z3207,(R Z7772 u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3386,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1012 u24 24),Z4414,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z6002 u44 44) u68 68) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2760,Z7132,Z2760,Z2760⟩⟩,⟨⟨(R u1 Z424 1),Z3635,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u88 Z1242 88),Z4688,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z2139 u44 44),(R (R Z6603 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2899,(R Z7358 u116 116),Z2899,Z2899⟩⟩,⟨⟨Z665,Z3875,Z665,Z665⟩,⟨(R u91 Z1426 91),(R Z5088 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R Z6776 u68 68),Z2371,Z2371⟩,⟨(R Z3100 u116 116),(R (R (R Z7548 u44 44) u108 108) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4195,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u91 Z1586 91),Z5413,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,(R (R Z6894 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3259,(R (R Z7802 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3446,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4488,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1932 101),(R Z6086 u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2796,(R (R Z7157 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨Z497,Z3708,Z497,Z497⟩,⟨Z1318,Z4728,Z1318,Z1318⟩,⟨Z2170,(R (R (R Z6640 u44 44) u108 108) u116 116),Z2170,Z2170⟩,⟨(R u121 Z2933 121),Z7401,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z710,Z4072,Z710,Z710⟩,⟨(R Z1498 u85 85),(R Z5127 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2411,(R Z6800 u68 68),Z2411,Z2411⟩,⟨(R u121 Z3149 121),(R (R Z7715 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z826,Z4266,Z826,Z826⟩,⟨(R u88 Z1646 88),Z5490,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2589 u116 116),(R (R Z6985 u44 44) u108 108),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3276,(R (R Z7825 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z247,Z3519,Z247,Z247⟩,⟨(R u88 Z1136 88),Z4532,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1972 37),(R (R Z6321 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R (R Z7241 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z546 91),Z3757,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1364 27),Z4946,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2294 37),(R Z6726 u68 68),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2950 57),Z7465,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z729,(R Z4128 u14 14),Z729,Z729⟩,⟨(R Z1526 u14 14),(R Z5173 u14 14),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2437,(R (R (R Z6841 u44 44) u68 68) u108 108),Z2437,Z2437⟩,⟨Z3188,(R (R Z7748 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z906,Z4308,Z906,Z906⟩,⟨(R u36 Z1726 36),Z5601,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2650 36),(R (R Z7017 u44 44) u108 108),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3311,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,Z4322,Z922,Z922⟩,⟨(R Z1761 u100 100),Z5732,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2655 36),(R Z7031 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u72 Z284 72),Z3563,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1141,Z4544,Z1141,Z1141⟩,⟨(R u101 Z1987 101),Z6362,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2837,(R Z7253 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z570,Z3810,Z570,Z570⟩,⟨(R u27 Z1377 27),Z4953,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),(R Z6732 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2955 57),(R (R Z7471 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z738,(R Z4140 u14 14),Z738,Z738⟩,⟨Z1533,(R Z5179 u14 14),Z1533,Z1533⟩,⟨Z2445,(R (R (R Z6849 u44 44) u68 68) u108 108),Z2445,Z2445⟩,⟨Z3196,(R (R Z7753 u44 44) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),Z4364,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1830 36),Z5871,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7081,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3602,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u88 Z1231 88),Z4660,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u121 Z2102 121),Z6558,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2870,Z7284,Z2870,Z2870⟩⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,⟨(R u27 Z1397 27),Z5052,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6760 u68 68) u116 116),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7525,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z771,(R Z4174 u14 14),Z771,Z771⟩,⟨Z1552,Z5333,Z1552,Z1552⟩,⟨(R Z2484 u108 108),(R (R (R Z6868 u44 44) u68 68) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3219,(R (R Z7780 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4442,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u101 Z1893 101),(R Z6018 u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2771,(R Z7141 u116 116),Z2771,Z2771⟩⟩,⟨⟨Z455,Z3652,Z455,Z455⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4704,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2152,Z6618,Z2152,Z2152⟩,⟨(R u57 Z2914 57),(R (R Z7370 u44 44) u108 108),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z698,Z3888,Z698,Z698⟩,⟨Z1446,(R Z5095 u14 14),Z1446,Z1446⟩,⟨Z2378,(R Z6785 u68 68),Z2378,Z2378⟩,⟨(R u57 Z3106 57),(R (R Z7690 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u72 Z808 72),Z4226,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1597 91),Z5430,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2557,Z6924,Z2557,Z2557⟩,⟨Z3265,Z7811,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3470,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1103 21),Z4504,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1938 101),(R (R Z6141 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2803,(R (R Z7181 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨Z508,Z3724,Z508,Z508⟩,⟨Z1344,(R Z4907 u14 14),Z1344,Z1344⟩,⟨Z2207,(R (R Z6650 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z716,Z4098,Z716,Z716⟩,⟨Z1504,(R Z5140 u14 14),Z1504,Z1504⟩,⟨Z2417,(R Z6805 u68 68),Z2417,Z2417⟩,⟨Z3166,Z7733,Z3166,Z3166⟩⟩,⟨⟨(R u65 Z859 65),Z4284,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1655,Z5499,Z1655,Z1655⟩,⟨Z2594,(R Z6997 u116 116),Z2594,Z2594⟩,⟨Z3281,(R (R Z7830 u44 44) u108 108),Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3315,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z4334,Z931,Z931⟩,⟨(R u36 Z1773 36),Z5747,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2659 36),Z7050,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z317,Z3569,Z317,Z317⟩,⟨(R u21 Z1161 21),Z4552,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1998 101),(R Z6386 u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2853,(R (R Z7265 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R Z588 u44 44),Z3817,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),Z4960,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R Z6740 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2975 121),Z7478,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z747,(R Z4147 u14 14),Z747,Z747⟩,⟨Z1539,(R Z5187 u14 14),Z1539,Z1539⟩,⟨Z2455,(R Z6854 u68 68),Z2455,Z2455⟩,⟨Z3200,(R Z7759 u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4378,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5974 u68 68),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u101 Z2734 101),Z7090,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3615,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4668,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2122,Z6571,Z2122,Z2122⟩,⟨(R Z2881 u24 24),Z7312,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z637,Z3861,Z637,Z637⟩,⟨(R u27 Z1401 27),(R Z5066 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2361,(R Z6768 u68 68),Z2361,Z2361⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7539 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z775,(R Z4180 u14 14),Z775,Z775⟩,⟨(R u27 Z1560 27),Z5367,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),(R Z6876 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3239,(R Z7787 u116 116),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1051 21),Z4460,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1897 101),Z6058,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2778 u38 38),(R Z7148 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z480 u14 14),Z3668,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4714,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2163,(R (R Z6631 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u57 Z2924 57),(R (R Z7377 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z702,Z3915,Z702,Z702⟩,⟨(R u21 Z1467 21),(R Z5108 u14 14),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2382,(R Z6790 u68 68),Z2382,Z2382⟩,⟨(R u121 Z3132 121),Z7696,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u72 Z814 72),Z4246,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1622,Z5441,Z1622,Z1622⟩,⟨Z2574,Z6941,Z2574,Z2574⟩,⟨Z3269,(R (R Z7818 u44 44) u108 108),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1113,Z4512,Z1113,Z1113⟩,⟨(R u37 Z1959 37),Z6202,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2808,(R Z7198 u116 116),Z2808,Z2808⟩⟩,⟨⟨Z512,Z3746,Z512,Z512⟩,⟨Z1352,(R Z4915 u14 14),Z1352,Z1352⟩,⟨(R Z2220 u108 108),(R Z6713 u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2943 121),Z7447,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z720,Z4110,Z720,Z720⟩,⟨Z1511,(R Z5144 u14 14),Z1511,Z1511⟩,⟨Z2424,(R Z6833 u68 68),Z2424,Z2424⟩,⟨Z3174,(R Z7737 u116 116),Z3174,Z3174⟩⟩,⟨⟨Z885,Z4292,Z885,Z885⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5540,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2639,Z7006,Z2639,Z2639⟩,⟨Z3285,Z7836,Z3285,Z3285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z4344,Z935,Z935⟩,⟨(R Z1814 u100 100),Z5751,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2663 36),Z7063,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3575,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u88 Z1180 88),Z4628,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u36 Z2028 36),(R (R Z6507 u44 44) u108 108),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2857,Z7269,Z2857,Z2857⟩⟩,⟨⟨Z592,Z3830,Z592,Z592⟩,⟨(R u91 Z1385 91),Z4972,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2330,(R Z6750 u68 68),Z2330,Z2330⟩,⟨(R u121 Z2979 121),(R Z7485 u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z760,(R Z4158 u14 14),Z760,Z760⟩,⟨Z1544,Z5209,Z1544,Z1544⟩,⟨Z2465,(R (R Z6859 u68 68) u116 116),Z2465,Z2465⟩,⟨Z3204,(R (R Z7769 u44 44) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z1003,Z4408,Z1003,Z1003⟩,⟨(R u37 Z1882 37),(R Z5999 u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2753,Z7125,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3620,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4678,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2135,Z6590,Z2135,Z2135⟩,⟨Z2893,Z7350,Z2893,Z2893⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z3866,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u91 Z1422 91),(R Z5083 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,(R (R (R Z6772 u44 44) u68 68) u108 108),Z2367,Z2367⟩,⟨(R Z3077 u44 44),Z7545,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z784,(R Z4188 u14 14),Z784,Z784⟩,⟨(R u27 Z1570 27),Z5408,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R (R Z6880 u68 68) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3251,(R (R (R Z7799 u44 44) u108 108) u116 116),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3441,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4472,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1902 101),(R (R Z6074 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2786,(R (R (R Z7154 u44 44) u108 108) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R Z485 u14 14),Z3694,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4722,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2167 u108 108),(R (R (R Z6637 u44 44) u108 108) u116 116),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2930 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z706,Z4058,Z706,Z706⟩,⟨(R Z1494 u85 85),(R Z5120 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2406,(R Z6797 u68 68),Z2406,Z2406⟩,⟨(R u121 Z3142 121),(R (R Z7712 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z819,Z4258,Z819,Z819⟩,⟨(R Z1631 u24 24),Z5457,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2586,(R (R Z6952 u44 44) u108 108),Z2586,Z2586⟩,⟨Z3273,(R (R Z7822 u44 44) u108 108),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3512,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 Z1133 88),Z4526,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z1969 37),(R (R Z6267 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2815,(R (R Z7208 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨(R u27 Z531 27),Z3752,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1356,Z4938,Z1356,Z1356⟩,⟨(R u37 Z2284 37),(R Z6721 u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2947 57),Z7462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,(R Z4122 u14 14),Z724,Z724⟩,⟨(R Z1521 u14 14),(R Z5165 u14 14),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2432,(R Z6837 u68 68),Z2432,Z2432⟩,⟨Z3181,Z7743,Z3181,Z3181⟩⟩,⟨⟨Z901,Z4302,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5587,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2645 u116 116),Z7013,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z944 27),Z4356,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u36 Z1822 36),Z5857,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2667 36),Z7074,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u72 Z334 72),Z3591,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1200 u85 85),Z4652,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2058 u100 100),(R (R Z6543 u44 44) u108 108),(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨Z2862,(R (R (R Z7274 u44 44) u108 108) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R Z614 u108 108),Z3837,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1392 91),Z5005,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2350 u38 38),(R Z6756 u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2998,(R Z7518 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z765,(R Z4166 u14 14),Z765,Z765⟩,⟨Z1548,Z5322,Z1548,Z1548⟩,⟨Z2476,(R (R (R Z6864 u44 44) u68 68) u108 108),Z2476,Z2476⟩,⟨Z3208,(R (R Z7776 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1014 u24 24),Z4416,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1889 101),(R (R (R Z6003 u44 44) u68 68) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2762,(R Z7133 u116 116),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z437 65),Z3637,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4692,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R Z2140 u44 44),(R (R Z6604 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u88 Z2900 88),Z7359,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z666,Z3880,Z666,Z666⟩,⟨(R u91 Z1427 91),(R Z5089 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,(R Z6777 u68 68),Z2374,Z2374⟩,⟨(R Z3101 u108 108),(R (R Z7549 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4198,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1590 91),Z5414,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,Z6907,Z2548,Z2548⟩,⟨Z3260,Z7803,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3447,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z4490,Z1095,Z1095⟩,⟨(R u101 Z1933 101),Z6090,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2797,(R Z7163 u116 116),Z2797,Z2797⟩⟩,⟨⟨Z501,Z3713,Z501,Z501⟩,⟨Z1324,Z4730,Z1324,Z1324⟩,⟨(R Z2193 u44 44),(R (R Z6642 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2934 121),Z7403,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z711,Z4074,Z711,Z711⟩,⟨(R Z1499 u85 85),(R Z5131 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2412,(R Z6801 u68 68),Z2412,Z2412⟩,⟨(R u121 Z3150 121),(R (R Z7716 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z830,Z4268,Z830,Z830⟩,⟨(R u88 Z1647 88),Z5491,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2590 u116 116),Z6989,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3277,(R (R Z7826 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3521,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u88 Z1137 88),Z4536,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u37 Z1973 37),(R (R Z6322 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2827,Z7245,Z2827,Z2827⟩⟩,⟨⟨(R u91 Z548 91),Z3762,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1365 27),Z4947,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2296 37),(R (R Z6727 u68 68) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2951 57),Z7467,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z732,(R Z4130 u14 14),Z732,Z732⟩,⟨Z1527,(R Z5174 u14 14),Z1527,Z1527⟩,⟨Z2438,(R Z6843 u68 68),Z2438,Z2438⟩,⟨Z3192,(R (R Z7749 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z908,Z4312,Z908,Z908⟩,⟨(R Z1737 u38 38),Z5606,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2651,(R (R (R Z7018 u44 44) u108 108) u116 116),Z2651,Z2651⟩,Z3302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30535 ok30535)
