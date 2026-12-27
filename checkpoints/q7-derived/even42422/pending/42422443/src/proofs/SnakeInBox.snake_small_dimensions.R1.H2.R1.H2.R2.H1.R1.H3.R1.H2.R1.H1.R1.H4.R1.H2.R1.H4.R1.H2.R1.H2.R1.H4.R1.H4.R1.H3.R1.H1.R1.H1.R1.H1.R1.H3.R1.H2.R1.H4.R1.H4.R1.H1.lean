import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s24597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304192119652376) (lf 57349) (lf 57349)) (node (lf 1369129474180087848) (lf 6862999537914772619308) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8120885333) (lf 9445795893325266255886) (lf 8120885333) (lf 8120885333)) (lf 8121131093)) (node (node (lf 5704687645) (lf 954870335063883822) (lf 5704687645) (lf 5704687645)) (node (lf 35738222026797) (lf 16577708126) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699612375) (lf 8781532974780047196196) (lf 140202699612375) (lf 140202699612375)) (lf 141304224719037)) (node (node (lf 105014166282395) (lf 1144040762276560998) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197728441) (lf 122055320911886) (lf 141300197728441) (lf 141300197728441)) (node (lf 134705812644037) (lf 8707863122861712195676) (lf 134705812644037) (lf 134705812644037)) (lf 3162371)) (node (node (lf 8412526037914533249156) (lf 9150296715071022415900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832738501) (lf 127556503011396) (lf 14832738501) (lf 14832738501)) (lf 8389500973) (lf 3162443))) (node (node (node (lf 1335443) (lf 109964250284060) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123072213014) (lf 900822192135553076) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 8781587012478017601562) (lf 6376087579) (lf 6376087579)) (lf 991351)) (node (node (lf 12349284502) (lf 1144021519816441908) (lf 12349284502) (lf 12349284502)) (node (lf 95509714830349899919622172) (lf 1062947928685772826) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332689952801) (lf 990906273405468714) (lf 53332689952801) (lf 53332689952801)) (lf 115457138711704186634747998)) (node (node (lf 35736342732825) (lf 6420178589958019465240) (lf 35736342732825) (lf 35736342732825)) (node (lf 1459212463387459588) (lf 130852219371546) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 131407277777123) (lf 3227925)) (node (node (lf 1044936279962468516) (lf 7084333436405832597532) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040730831) (lf 140751448047696) (lf 16040730831) (lf 16040730831)) (lf 69826438291503) (lf 3244381))) (node (node (node (lf 122891) (lf 1135014319085289502) (lf 122891) (lf 122891)) (node (lf 4362543157) (lf 1117018065336205412) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 7305793446681575456800) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056315)) (node (node (lf 981886983952621714) (lf 117661167542358) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100905971869) (lf 1062952878165819452) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474257) (lf 8707800059272789360708) (lf 141302345474257) (lf 141302345474257)) (lf 70927023841345)) (node (node (lf 12953329821) (lf 6641611576436974796824) (lf 12953329821) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 107763145932836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047258153) (lf 3178789)) (node (node (lf 59927477723179) (lf 7084324430306089467934) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698586323) (lf 6051225688587089690638) (lf 14698586323) (lf 14698586323)) (lf 1056879) (lf 3408231))) (node (node (node (lf 13892837519) (lf 878297596391964716) (lf 13892837519) (lf 13892837519)) (node (lf 16711622809) (lf 12013830180) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 9445732852826087604256) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889492541)) (node (node (lf 12684861595) (lf 1026938375871692886) (lf 12684861595) (lf 12684861595)) (node (lf 12953575583) (lf 999913478498795600) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 9445669823322025230406) (lf 57731139018789) (lf 57731139018789)) (lf 8657838145)) (node (node (lf 55528357437477) (lf 8265096191712208519192) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328519692063621130) (lf 15838576682) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1117020815994978472) (lf 3309885)) (node (node (lf 61026049810447) (lf 8265006128515753967656) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269653364932) (lf 7231970431693979353102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056437) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 963877532842246168) (lf 286727) (lf 286727)) (node (lf 1532083) (lf 7084387488397454164012) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 7231862351899992031258) (lf 8120885273) (lf 8120885273)) (lf 8389566517)) (node (node (lf 10182981059645553180676) (lf 1135014320159031342) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 33539064504349) (lf 16577822828) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194654) (lf 9445723847825856102436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104664527069)) (node (node (lf 7010483411371519295630) (lf 5829873772398985314328) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445602264933595545760) (lf 140747018862606) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079461) (lf 9445777921807710224476) (lf 134706081079461) (lf 134706081079461)) (lf 3293443)) (node (node (lf 6912598055) (lf 900812294920142876) (lf 6912598055) (lf 6912598055)) (node (lf 1810637) (lf 114362497499206) (lf 1810637) (lf 1810637)) (lf 139104127639725) (lf 3293515))) (node (node (node (lf 303109) (lf 1026927927893983260) (lf 303109) (lf 303109)) (node (lf 1515671) (lf 9371810779537410097204) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 9445723842328297963546) (lf 14832853147) (lf 14832853147)) (lf 2089207)) (node (node (lf 32437673631771) (lf 1035935129162006586) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472891) (lf 882803944261713956) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321697) (lf 1153042459476590634) (lf 6510321697) (lf 6510321697)) (lf 141304358985967)) (node (node (lf 10625756950164884652056) (lf 8264852997332330070040) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7822338331541218279556) (lf 103364830920736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407143526599) (lf 3162395)) (node (node (lf 32438747504683) (lf 7896017197248293535772) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 130856648556636) (lf 16040845519) (lf 16040845519)) (lf 140203773452463) (lf 3162463))) (node (node (node (lf 1417349) (lf 878300894658461736) (lf 1417349) (lf 1417349)) (node (lf 8120705081) (lf 9150593983432754987092) (lf 8120705081) (lf 8120705081)) (node (lf 123709890978005) (lf 8707745996286051516448) (lf 123709890978005) (lf 123709890978005)) (lf 17114833147)) (node (node (lf 51129505521691) (lf 136352865214584) (lf 51129505521691) (lf 51129505521691)) (node (lf 9298023808194401632412) (lf 999906881429028932) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9445746397716005126304) (lf 8707854102468317904964) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 8658083937)) (node (node (lf 15100813465) (lf 9297942723055982067736) (lf 15100813465) (lf 15100813465)) (node (lf 128107132035271) (lf 122056797306916) (lf 128107132035271) (lf 128107132035271)) (lf 128108608659657) (lf 3195179)) (node (node (lf 59927477723173) (lf 6862963506918730334248) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698569875) (lf 8559982882616152113166) (lf 14698569875) (lf 14698569875)) (lf 1056877) (lf 3309935))) (node (node (node (lf 14027071631) (lf 109964250415148) (lf 14027071631) (lf 14027071631)) (node (lf 67623924883483) (lf 12617932860) (lf 67623924883483) (lf 67623924883483)) (node (lf 1826911) (lf 846766893926006820) (lf 1826911) (lf 1826911)) (lf 114852675792889672658419772)) (node (node (lf 14832378013) (lf 1144031966183538774) (lf 14832378013) (lf 14832378013)) (node (lf 17114325179) (lf 1062970470351863900) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 9445777909713082318918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358969569)) (node (node (lf 88255274378863047984037892) (lf 9150548914451132366872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925325) (lf 108864268189756) (lf 1925325) (lf 1925325)) (lf 7449960491) (lf 3522881)) (node (node (lf 130853629116558) (lf 1026930677478359080) (lf 130853629116558) (lf 130853629116558)) (node (lf 1098999269653364932) (lf 8191237152325639897102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056439) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999920173121560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094074917) (lf 8265006130714777223212) (lf 4094074917) (lf 4094074917)) (node (lf 8120967193) (lf 8781496940485470027802) (lf 8120967193) (lf 8120967193)) (lf 16712114389)) (node (node (lf 14429642899) (lf 109964250480692) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977645) (lf 17181892736) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 882808885621522474) (lf 1843297) (lf 1843297)) (lf 9445872513900345131228)) (node (node (lf 8191210140627843072142) (lf 7084252369413516525592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 103364428267546) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 9445804950002544263272) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162383)) (node (node (lf 15503515811) (lf 9297915703657241051164) (lf 15503515811) (lf 15503515811)) (node (lf 5436465167) (lf 129755660517446) (lf 5436465167) (lf 5436465167)) (lf 1067481769849749676) (lf 3244369))) (node (node (node (lf 1613957) (lf 878294296917508126) (lf 1613957) (lf 1613957)) (node (lf 1466519) (lf 1035937877941076026) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 9445777885523826507802) (lf 14698569883) (lf 14698569883)) (lf 8658034793)) (node (node (lf 85232590957989897477251082) (lf 963877535526600768) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557138605) (lf 1153057305299779620) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838161) (lf 8707746011679214305340) (lf 8657838161) (lf 8657838161)) (lf 140203773386943)) (node (node (lf 10805829789) (lf 8264898033328603856920) (lf 10805829789) (lf 10805829789)) (node (lf 12027664488512300269574) (lf 120957017227296) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076843046387410583718) (lf 3293467)) (node (node (lf 90068884532266470469812234) (lf 7822284264148849655836) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 130856782774366) (lf 1712209) (lf 1712209)) (lf 1076488969238724782) (lf 3342687))) (node (node (node (lf 9961448981879698046982) (lf 954870334661230632) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12416622761) (lf 9372063005305799114848) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928845) (lf 8560226086891635212320) (lf 123709890928845) (lf 123709890928845)) (lf 17114816747)) (node (node (lf 4093911069) (lf 1008922877850550356) (lf 4093911069) (lf 4093911069)) (node (lf 4362592287) (lf 1062957276212330564) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 8781650085962545086532) (lf 15504023779) (lf 15504023779)) (lf 70926889590881)) (node (node (lf 2885984291) (lf 7822284261949826400280) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747652) (lf 140748495257636) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 128108608430249) (lf 3522861)) (node (node (lf 15906218149) (lf 6862972514117985091624) (lf 15906218149) (lf 15906218149)) (node (lf 7852499029) (lf 7231844330904412749838) (lf 7852499029) (lf 7852499029)) (lf 860241) (lf 3424627))) (node (node (node (lf 221203) (lf 1035935128222482476) (lf 221203) (lf 221203)) (node (lf 138001394393243) (lf 16577511494) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364418591) (lf 7231970443788607258660) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768237)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 87970459942926) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 8707854109065387671632) (lf 128108474425541) (lf 128108474425541)) (lf 141304224751809)) (node (node (lf 99517413531813) (lf 9298167903037351002136) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794243) (lf 127555966140476) (lf 1794243) (lf 1794243)) (lf 16846266603) (lf 3227973)) (node (node (lf 385069) (lf 8265096200508301541416) (lf 385069) (lf 385069)) (node (lf 122609976631495) (lf 9445615749340171108366) (lf 122609976631495) (lf 122609976631495)) (lf 2056371) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 878297595318222876) (lf 1597573) (lf 1597573)) (node (lf 1098981675520925874) (lf 8265006131814288850990) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 8560172040397571784730) (lf 1794139) (lf 1794139)) (lf 16980549813)) (node (node (lf 1253401) (lf 1026927929504596020) (lf 1253401) (lf 1253401)) (node (lf 68723839311901) (lf 1062947927880466446) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338129) (lf 1044942872669356074) (lf 6510338129) (lf 6510338129)) (lf 9335178535360133824700)) (node (node (lf 53328528793629) (lf 8264843990133075312664) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630403) (lf 120956614574106) (lf 1630403) (lf 1630403)) (lf 9003074085041038983332) (lf 3293455)) (node (node (lf 7046766629) (lf 7084324429206577840156) (lf 7046766629) (lf 7046766629)) (node (lf 6375989263) (lf 122059750096976) (lf 6375989263) (lf 6375989263)) (lf 1957999) (lf 3227993))) (node (node (node (lf 13355835527) (lf 109964250300446) (lf 13355835527) (lf 13355835527)) (node (lf 1368215) (lf 9371954901322555981888) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 9445471644047699640352) (lf 68725987057749) (lf 68725987057749)) (lf 9445854497302812360888)) (node (node (lf 837756402579759250) (lf 1116999922857476160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472877) (lf 129754385449002) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490653) (lf 8707755023276515573828) (lf 141302345490653) (lf 141302345490653)) (lf 9445881518900173848766)) (node (node (lf 12953329823) (lf 900814493674995736) (lf 12953329823) (lf 12953329823)) (node (lf 127008023044231) (lf 130852622024736) (lf 127008023044231) (lf 127008023044231)) (lf 57731273498665) (lf 3211553)) (node (node (lf 4094009387) (lf 1135017067730141212) (lf 4094009387) (lf 4094009387)) (node (lf 15101206729) (lf 140753058660456) (lf 15101206729) (lf 15101206729)) (lf 8657952877) (lf 3424613))) (node (node (node (lf 10671480967) (lf 1035935127954047016) (lf 10671480967) (lf 10671480967)) (node (lf 12953526425) (lf 12013748250) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 8191345248612301635616) (lf 139103322218653) (lf 139103322218653)) (lf 16846119099)) (node (node (lf 10478164998020239958042) (lf 1135023667417153620) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341871) (lf 936857586157355078) (lf 8523341871) (lf 8523341871)) (node (lf 15772442787) (lf 8781713136357328388164) (lf 15772442787) (lf 15772442787)) (lf 70926889394241)) (node (node (lf 15235080355) (lf 1008916277895102488) (lf 15235080355) (lf 15235080355)) (node (lf 745551) (lf 13959299114) (lf 745551) (lf 745551)) (lf 136904835670185) (lf 3424567)) (node (node (lf 3154468903) (lf 900822191330246696) (lf 3154468903) (lf 3154468903)) (node (lf 6241820741) (lf 6936714440123032567822) (lf 6241820741) (lf 6241820741)) (lf 958563) (lf 3449251))) (node (node (node (lf 945853788618670227) (lf 878300895061114926) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126003273486450842) (lf 16577593424) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862875) (lf 7674728330355460833316) (lf 140202833862875) (lf 140202833862875)) (lf 139105067180221)) (node (node (lf 52229017165851) (lf 1135032463510175844) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543137) (lf 107761669537806) (lf 4362543137) (lf 4362543137)) (node (lf 125909316706469) (lf 8781650092559614853200) (lf 125909316706469) (lf 125909316706469)) (lf 1157564759124410560)) (node (node (lf 125906229502117) (lf 7084261378811794538524) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027432133) (lf 108864805060676) (lf 14027432133) (lf 14027432133)) (lf 1941613) (lf 3211591)) (node (node (lf 4362444841) (lf 9371954888128416448552) (lf 4362444841) (lf 4362444841)) (node (lf 1108003719927611542) (lf 8707854072781503954958) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9224480056518695862450) (lf 878294296514854936))))) (node (node (node (node (node (lf 155653) (lf 878307490654584856) (lf 155653) (lf 155653)) (node (lf 434227) (lf 7084360466799689891884) (lf 434227) (lf 434227)) (node (lf 5839167513) (lf 7231844337501482516506) (lf 5839167513) (lf 5839167513)) (lf 8121131061)) (node (node (lf 10182981046451145162756) (lf 1008913530592428078) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35738222026781) (lf 15570722920) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579551) (lf 9445615761434799013924) (lf 140202699579551) (lf 140202699579551)) (lf 141304224653533)) (node (node (lf 122606352326811) (lf 1135043458626453624) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197728417) (lf 127552879132686) (lf 141300197728417) (lf 141300197728417)) (node (lf 134705812644005) (lf 8781650099156684619868) (lf 134705812644005) (lf 134705812644005)) (lf 3195139)) (node (node (lf 8412526040113556504708) (lf 6641584557038233780252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906480325) (lf 129755526299716) (lf 15906480325) (lf 15906480325)) (lf 13429788191944845590572) (lf 3195211))) (node (node (node (lf 1597587) (lf 954870333855924252) (lf 1597587) (lf 1597587)) (node (lf 1515699) (lf 7822284277342989189172) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 9445669799132769419290) (lf 14967087323) (lf 14967087323)) (lf 1040503)) (node (node (lf 101165808427158) (lf 878307492936286266) (lf 101165808427158) (lf 101165808427158)) (node (lf 95509714830349899516968988) (lf 882803943993278496) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329633) (lf 999913472794427434) (lf 70925010329633) (lf 70925010329633)) (lf 115457138711704186634747966)) (node (node (lf 53330676293661) (lf 7084261376612771282968) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459221259480481796) (lf 140747824168986) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 131407277777095) (lf 3277077)) (node (node (lf 127554691580068) (lf 7822203199355556839452) (lf 127554691580068) (lf 127554691580068)) (node (lf 14966972615) (lf 122060555403356) (lf 14966972615) (lf 14966972615)) (lf 110621361574202983892762670) (lf 3277149))) (node (node (node (lf 221195) (lf 1144021518340046878) (lf 221195) (lf 221195)) (node (lf 3825639465) (lf 1117019164847833190) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861148) (lf 8117450185926272122912) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523849851)) (node (node (lf 1286173) (lf 123158725681248) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 891820490371940420) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345474209) (lf 8781587035567761784900) (lf 141302345474209) (lf 141302345474209)) (lf 8658083961)) (node (node (lf 15100813469) (lf 7084333434206809341976) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 108862657576996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500738601) (lf 3195173)) (node (node (lf 4094009381) (lf 7084360459103108497438) (lf 4094009381) (lf 4094009381)) (node (lf 14295916691) (lf 6936669404126758780942) (lf 14295916691) (lf 14295916691)) (lf 909393) (lf 3424615))) (node (node (node (lf 927837191354310790) (lf 878300894926897196) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1531963) (lf 16577232932) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 9445777888822361391136) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889361469)) (node (node (lf 14832345243) (lf 1035945575126450262) (lf 14832345243) (lf 14832345243)) (node (lf 17114341567) (lf 1112511167710609488) (lf 17114341567) (lf 17114341567)) (node (lf 59930162274341) (lf 8560280150977884684358) (lf 59930162274341) (lf 59930162274341)) (lf 141304359002361)) (node (node (lf 55528894308389) (lf 9150539907251877609496) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695949) (lf 15972810794) (lf 1695949) (lf 1695949)) (lf 1925227) (lf 3326269)) (node (node (lf 131404458745999) (lf 9150449844055423057960) (lf 131404458745999) (lf 131404458745999)) (node (lf 120960574963908) (lf 8117414147233648443406) (lf 120960574963908) (lf 120960574963908)) (lf 2007267) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 1008913529116033048) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 900822191598682156) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 8707601877799440515098) (lf 8120967253) (lf 8120967253)) (lf 7852564565)) (node (node (lf 10671562903) (lf 1144021519413788718) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860085) (lf 15973376110) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161129118) (lf 8707863092075386617892) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139104664527037)) (node (node (lf 8191075032088930599054) (lf 6198808653873847435288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027620231151776) (lf 87971265249306) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 130307497435301) (lf 9445795936206219739228) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 11745435815) (lf 8264898035527627112476) (lf 11745435815) (lf 11745435815)) (node (lf 1941709) (lf 120959567364166) (lf 1941709) (lf 1941709)) (lf 139104127590573) (lf 3342667))) (node (node (node (lf 565253) (lf 1116999920441557020) (lf 565253) (lf 565253)) (node (lf 2023609) (lf 1035937877538422836) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 8560289133987883630618) (lf 14967070931) (lf 14967070931)) (lf 2023655)) (node (node (lf 32437539397651) (lf 1144021520219095098) (lf 32437539397651) (lf 32437539397651)) (node (lf 139100906021045) (lf 1112496871106445348) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313297) (lf 1071978764487606314) (lf 70925010313297) (lf 70925010313297)) (lf 141304358985951)) (node (node (lf 10625756967207516225564) (lf 6346436649659320827928) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412634141899923931268) (lf 107762877497376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143297191) (lf 3195163)) (node (node (lf 90067113590792198824411146) (lf 8264952078723155656732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972559) (lf 140752253354076) (lf 14966972559) (lf 14966972559)) (lf 140203773255855) (lf 3211615))) (node (node (node (lf 1417373) (lf 878304193193394216) (lf 1417373) (lf 1417373)) (node (lf 8120639529) (lf 8412724221582542372950) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 9445615759235775758368) (lf 139103322218715) (lf 139103322218715)) (lf 16980599019)) (node (node (lf 4093878299) (lf 138551888470140) (lf 4093878299) (lf 4093878299)) (node (lf 9298010295745849426076) (lf 1112511166905303108) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1153045214564843680) (lf 8781641078763290329156) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 8658083905)) (node (node (lf 123708011454617) (lf 7084360455804573614104) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107132035269) (lf 127554355527716) (lf 128107132035269) (lf 128107132035269)) (lf 128108608659625) (lf 3244331)) (node (node (lf 11068532865973856059428) (lf 7084324435803647606824) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1744981) (lf 6051252710184853962766) (lf 1744981) (lf 1744981)) (lf 893009) (lf 3457393))) (node (node (node (lf 1712289) (lf 954870334929666092) (lf 1712289) (lf 1712289)) (node (lf 94905178124558541550665770) (lf 13154803780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 882795691481841700) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658288700)) (node (node (lf 121508719763613) (lf 1026943873429831776) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819226783) (lf 1112518865902731368) (lf 12819226783) (lf 12819226783)) (node (lf 107598382910851810972958756) (lf 9445795924111591833670) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 141304358969537)) (node (node (lf 88255274414894044026257412) (lf 9298122867041077215256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695939) (lf 114361826410556) (lf 1695939) (lf 1695939)) (lf 8255266859) (lf 3547567)) (node (node (lf 130854635823246) (lf 1035937876733116456) (lf 130854635823246) (lf 130854635823246)) (node (lf 134155184283844) (lf 8560172033800502018062) (lf 134155184283844) (lf 134155184283844)) (lf 2023635) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337380) (lf 8412580083304722071596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956272724) (lf 7674728324857902694426) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 16712114357)) (node (node (lf 10671546503) (lf 954870335466537012) (lf 10671546503) (lf 10671546503)) (node (lf 35738221977629) (lf 882803942785318926) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338141) (lf 891816085010481194) (lf 6510338141) (lf 6510338141)) (lf 9445872513900345131196)) (node (node (lf 1318945) (lf 900805697581842456) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 107762474844186) (lf 565315) (lf 565315)) (node (lf 8707908163813707907236) (lf 9445804952201567518828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211535)) (node (node (lf 11745419399) (lf 6420241642551826022428) (lf 11745419399) (lf 11745419399)) (node (lf 6375989319) (lf 130855172161606) (lf 6375989319) (lf 6375989319)) (lf 1135037413930401964) (lf 3260753))) (node (node (node (lf 13221798021) (lf 878297595452440606) (lf 13221798021) (lf 13221798021)) (node (lf 1564839) (lf 1135017069743407162) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 8781713113267584204826) (lf 16846119067) (lf 16846119067)) (lf 113643749955258445950943288)) (node (node (lf 85232590957988797898440714) (lf 1008913531800387648) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557138589) (lf 107764152565802) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510223393) (lf 8781532987974186729532) (lf 6510223393) (lf 6510223393)) (lf 9445881521099734106334)) (node (node (lf 106113677910173) (lf 8412471985918548705304) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106338197510) (lf 122056528871456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870067985174806694) (lf 3326235)) (node (node (lf 90068884532267569981440010) (lf 8265006121918684200988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223439) (lf 140752387571806) (lf 6510223439) (lf 6510223439)) (lf 1144045712696787118) (lf 3514795))) (node (node (node (lf 9961593097067773902854) (lf 963877533915988008) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416622745) (lf 9372081019704308629600) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 8707800039481580060704) (lf 139103322218709) (lf 139103322218709)) (lf 17114816731)) (node (node (lf 6241394717) (lf 1026937276360065108) (lf 6241394717) (lf 6241394717)) (node (lf 8523358271) (lf 1112518863486812228) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 8707908145663846449220) (lf 15772459235) (lf 15772459235)) (lf 70926889590849)) (node (node (lf 2886000675) (lf 8265006119719660945432) (lf 2886000675) (lf 2886000675)) (node (lf 127556839325892) (lf 12616957994) (lf 127556839325892) (lf 127556839325892)) (lf 136904835899593) (lf 3178801)) (node (node (lf 15906349229) (lf 7084360464600666636328) (lf 15906349229) (lf 15906349229)) (node (lf 761941) (lf 7674566188674247294990) (lf 761941) (lf 761941)) (lf 1056849) (lf 3252619))) (node (node (node (lf 679955) (lf 1116999921515298860) (lf 679955) (lf 679955)) (node (lf 855787295844221082) (lf 13959299123) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 7305757420083579682852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768221)) (node (node (lf 18144022454295) (lf 1144037463741677664) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362575905) (lf 90169483231246) (lf 4362575905) (lf 4362575905)) (node (lf 128108474425509) (lf 9445723872015111913552) (lf 128108474425509) (lf 128108474425509)) (lf 141304224555201)) (node (node (lf 125905692598437) (lf 9371954879332323426328) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925315) (lf 129754989428796) (lf 1925315) (lf 1925315)) (lf 16040943843) (lf 3260741)) (node (node (lf 4362461225) (lf 8412724196293774934056) (lf 4362461225) (lf 4362461225)) (node (lf 122609976533143) (lf 8191291195521168441358) (lf 122609976533143) (lf 122609976533143)) (lf 1859795) (lf 107213926793227)))) (node (node (node (node (lf 1204359) (lf 878300893853155356) (lf 1204359) (lf 1204359)) (node (lf 1098979476296319140) (lf 954873083842953262) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376104027) (lf 8707745992987516633114) (lf 6376104027) (lf 6376104027)) (lf 16443547861)) (node (node (lf 270361) (lf 1035935128759353396) (lf 270361) (lf 270361)) (node (lf 68723570810925) (lf 882803943590625306) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838175) (lf 1062957271447273514) (lf 8657838175) (lf 8657838175)) (lf 9445872510601273245884)) (node (node (lf 35736342749209) (lf 9150287705672744402968) (lf 35736342749209) (lf 35736342749209)) (node (lf 1728707) (lf 122056126218266) (lf 1728707) (lf 1728707)) (lf 1892455) (lf 3326223)) (node (node (lf 128104447402149) (lf 900814493943431196) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731087) (lf 127557308317776) (lf 7449731087) (lf 7449731087)) (lf 8523735143) (lf 3277145))) (node (node (node (lf 13355901063) (lf 954870333990141982) (lf 13355901063) (lf 13355901063)) (node (lf 2023591) (lf 1008923977697722454) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 936836688792338464) (lf 68725987057693) (lf 68725987057693)) (lf 1153058410315284664)) (node (node (lf 981871590655615122) (lf 1135014321366990912) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139101174472861) (lf 882808893070671932) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212065) (lf 8781541999571487998020) (lf 123710025212065) (lf 123710025212065)) (lf 2105473)) (node (node (lf 15100813471) (lf 7822194189957278826520) (lf 15100813471) (lf 15100813471)) (node (lf 8486466157489772093634) (lf 140748226822176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8121032807) (lf 3244321)) (node (node (lf 7315234859) (lf 9298113862040845713436) (lf 7315234859) (lf 7315234859)) (node (lf 1008921229322191048) (lf 130857722298476) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 909421) (lf 3457381))) (node (node (node (lf 11745222791) (lf 1116999921246863400) (lf 11745222791) (lf 11745222791)) (node (lf 16711688377) (lf 16577151002) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 9445723845626832846880) (lf 139103053717661) (lf 139103053717661)) (lf 9372081034554964132026)) (node (node (lf 10805813403) (lf 1144030866671910996) (lf 10805813403) (lf 10805813403)) (node (lf 8523341855) (lf 1112503470458011718) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 9445795923012080205892) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 8658034785)) (node (node (lf 1017911383462019235) (lf 1117002668952191000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 745539) (lf 14764703786) (lf 745539) (lf 745539)) (lf 1117020816129425608) (lf 3359035)) (node (node (lf 3154468879) (lf 900825489865179176) (lf 3154468879) (lf 3154468879)) (node (lf 7852433477) (lf 8191093037137563779086) (lf 7852433477) (lf 7852433477)) (lf 1007715) (lf 3473785))) (node (node (node (lf 3557007385) (lf 878304193596047406) (lf 3557007385) (lf 3557007385)) (node (lf 1126004372998078618) (lf 14764703795) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 8117450188125295378468) (lf 140202833862871) (lf 140202833862871)) (lf 139105067049149)) (node (node (lf 52229017165839) (lf 1144039662764933220) (lf 52229017165839) (lf 52229017165839)) (node (lf 8657575969) (lf 108861181181966) (lf 8657575969) (lf 8657575969)) (node (lf 134706081112293) (lf 9445732879214366670928) (lf 134706081112293) (lf 134706081112293)) (lf 1157564759124213952)) (node (node (lf 6641602578041397330052) (lf 7822131141761518780444) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14832771277) (lf 114362363281476) (lf 14832771277) (lf 14832771277)) (lf 7315742821) (lf 3227975)) (node (node (lf 368681) (lf 7084333445201925619756) (lf 368681) (lf 368681)) (node (lf 1108007568553853078) (lf 8560289127390813863950) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2007157) (lf 878296495538143256))))) (node (node (node (node (node (lf 286725) (lf 109964250251288) (lf 286725) (lf 286725)) (node (lf 483379) (lf 900818893063749676) (lf 483379) (lf 483379)) (node (lf 8120967255) (lf 7674566195271317061658) (lf 8120967255) (lf 8120967255)) (lf 8389566565)) (node (node (lf 10182981059645553180690) (lf 1035935128356700206) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 68723839311931) (lf 16577790056) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 8117504231320823922724) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224653501)) (node (node (lf 105014032031887) (lf 1144050657881211000) (lf 105014032031887) (lf 105014032031887)) (node (lf 869299194305118368) (lf 129751902421006) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108474179749) (lf 9445732885811436437596) (lf 128108474179749) (lf 128108474179749)) (lf 3227907)) (node (node (lf 8412526040113757855876) (lf 6862945485923151052828) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679557) (lf 130855037943876) (lf 1679557) (lf 1679557)) (lf 139104127639781) (lf 3244363))) (node (node (node (lf 1597603) (lf 963877533110681628) (lf 1597603) (lf 1597603)) (node (lf 1564857) (lf 7896071253637961613364) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 8191345245313766752282) (lf 14832853203) (lf 14832853203)) (lf 974951)) (node (node (lf 12349341849) (lf 109964250529850) (lf 12349341849) (lf 12349341849)) (node (lf 106115557187757) (lf 1112503467907874848) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321745) (lf 1153035862406725674) (lf 6510321745) (lf 6510321745)) (lf 115457138711704186634616894)) (node (node (lf 53330676293657) (lf 900806797093486616) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910645915652) (lf 90170691190816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131407277777063) (lf 3293461)) (node (node (lf 127555698237606) (lf 7084360458003596869660) (lf 127555698237606) (lf 127555698237606)) (node (lf 16040714439) (lf 127558113624156) (lf 16040714439) (lf 16040714439)) (lf 140203773485287) (lf 3293533))) (node (node (node (lf 352267) (lf 878296496611885096) (lf 352267) (lf 352267)) (node (lf 8120639541) (lf 8265105231896812109908) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 8191237162221244547104) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615675)) (node (node (lf 2214830107) (lf 125357748936804) (lf 2214830107) (lf 2214830107)) (node (lf 7084401006900703232156) (lf 1112497972765573188) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1013431976714698912) (lf 8191345268403510935620) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023808609)) (node (node (lf 123708011454621) (lf 7822203197156533583896) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912455614661) (lf 114360215797796) (lf 114912455614661) (lf 114912455614661)) (lf 8121032745) (lf 3309861)) (node (node (lf 7315234853) (lf 7084387480700872769566) (lf 7315234853) (lf 7315234853)) (node (lf 14698602707) (lf 7231817309306648477710) (lf 14698602707) (lf 14698602707)) (lf 893033) (lf 3195245))) (node (node (node (lf 1319055) (lf 878304193461829676) (lf 1319055) (lf 1319055)) (node (lf 34638710399019) (lf 1466410) (lf 34638710399019) (lf 34638710399019)) (node (lf 9298154428528259072156) (lf 9445795903220870905888) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 68726792364093)) (node (node (lf 121508719730843) (lf 1117010368419266646) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 1062963873282097232) (lf 12819325103) (lf 12819325103)) (node (lf 64328208785445) (lf 8707854103567829532742) (lf 64328208785445) (lf 64328208785445)) (lf 141304359002337)) (node (node (lf 55528894341157) (lf 8265105198911463276568) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679555) (lf 17180917802) (lf 1679555) (lf 1679555)) (lf 7449976939) (lf 3350935)) (node (node (lf 104465350049934) (lf 954873083440300072) (lf 104465350049934) (lf 104465350049934)) (node (lf 134155184283858) (lf 8560136005003482988558) (lf 134155184283858) (lf 134155184283858)) (lf 2007251) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 1026927927625547800) (lf 548883) (lf 548883)) (node (lf 1466515) (lf 9297996777246626889772) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 936833390257455130) (lf 6510256153) (lf 6510256153)) (lf 16980582645)) (node (node (lf 14429659287) (lf 878304193998700596) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860077) (lf 16577839214) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918370892693662) (lf 8781650068370359042084) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139104664395965)) (node (node (lf 8191210140627843104918) (lf 6420169582758764707864) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231119008) (lf 90170288537626) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 134705543946405) (lf 9445804943405474496604) (lf 134705543946405) (lf 134705543946405)) (lf 3326211)) (node (node (lf 15503532199) (lf 8412471988117571960860) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 122059079008326) (lf 5436465223) (lf 5436465223)) (lf 1135037413930598604) (lf 3178833))) (node (node (node (lf 4630814725) (lf 1135014318951071772) (lf 4630814725) (lf 4630814725)) (node (lf 1564851) (lf 1135017069340753972) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 8781650062872800903194) (lf 16846151899) (lf 16846151899)) (lf 2023639)) (node (node (lf 85231410240267290920763402) (lf 109964250579008) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139100906021037) (lf 936847139790258212) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555735073) (lf 8117450201319434911804) (lf 53332555735073) (lf 53332555735073)) (lf 141304358887647)) (node (node (lf 10625756967207516225560) (lf 900812294651707416) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670172895966150788) (lf 108862389141536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266394310) (lf 3244315)) (node (node (lf 90068884478223274941366282) (lf 7084387479601361141788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714383) (lf 127558247841886) (lf 16040714383) (lf 16040714383)) (lf 1144045712696983758) (lf 3244383))) (node (node (node (lf 112161730035844) (lf 878307491728326696) (lf 112161730035844) (lf 112161730035844)) (node (lf 8120639513) (lf 9150593984532266614870) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 9445624766435030515744) (lf 139103053766869) (lf 139103053766869)) (lf 16980599003)) (node (node (lf 6241361947) (lf 139651400097918) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808193998979228) (lf 1044942877702815812) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214430625952) (lf 8560289157077627813956) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023611969)) (node (node (lf 15101075617) (lf 8264952076524132401176) (lf 15101075617) (lf 15101075617)) (node (lf 1044949476249747652) (lf 129753378816036) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 136904835915977) (lf 3309867)) (node (node (lf 12684992677) (lf 900814494748737576) (lf 12684992677) (lf 12684992677)) (node (lf 5704933445) (lf 720654008523685902) (lf 5704933445) (lf 5704933445)) (lf 8657903697) (lf 3482023))) (node (node (node (lf 13959954574) (lf 1008913530458210348) (lf 13959954574) (lf 13959954574)) (node (lf 94905178124558541550665754) (lf 16577495108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 891802890870800420) (lf 53332690001951) (lf 53332690001951)) (lf 114852675792889672121417788)) (node (node (lf 14832607389) (lf 1035951072684589152) (lf 14832607389) (lf 14832607389)) (node (lf 17114325167) (lf 1153057310265835630) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304034852) (lf 8191345275000580702288) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141304358772929)) (node (node (lf 88255274414894044227608580) (lf 8412724187497681911832) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1794255) (lf 120958896275516) (lf 1794255) (lf 1794255)) (lf 16040960235) (lf 3178821)) (node (node (lf 1071961176664227982) (lf 1117002670025932840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 8707745986390446866446) (lf 1761367) (lf 1761367)) (lf 2056419) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 878294296783290396) (lf 1204357) (lf 1204357)) (node (lf 134702859460773) (lf 9298023798844391161900) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549291054145634328) (lf 8117450182627737239578) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16980549861)) (node (node (lf 14429708439) (lf 963877534721294388) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311925) (lf 936847138313863182) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051153) (lf 936856480001851434) (lf 53332690051153) (lf 53332690051153)) (lf 9445872513900345000124)) (node (node (lf 18144022470681) (lf 7822122132363240767512) (lf 18144022470681) (lf 18144022470681)) (node (lf 581699) (lf 108861986488346) (lf 581699) (lf 581699)) (lf 9003056068993060733092) (lf 3244303)) (node (node (lf 15503581351) (lf 6641602571436743295004) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 140750776959046) (lf 7449731143) (lf 7449731143)) (lf 9298226494919463764140) (lf 3342673))) (node (node (node (lf 1105927) (lf 878300893987373086) (lf 1105927) (lf 1105927)) (node (lf 1564823) (lf 8265105220901695832128) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 9445804907121590779930) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956283625)) (node (node (lf 85232590957989897410068490) (lf 1026927930309902400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139101174472885) (lf 135802839924778) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838113) (lf 9445615774628938547260) (lf 8657838113) (lf 8657838113)) (lf 9445881521099734106302)) (node (node (lf 123705863954589) (lf 6420241640352802766872) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023060679) (lf 127554087092256) (lf 127008023060679) (lf 127008023060679)) (lf 1908841) (lf 3490077)) (node (node (lf 1417261) (lf 8412580074508629049372) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 129757942218856) (lf 184724396580942) (lf 184724396580942)) (lf 1144045712428351662) (lf 3375461))) (node (node (node (lf 9961593105863866925062) (lf 1008913530189774888) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16711622837) (lf 12013649934) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 8781587015776552484896) (lf 123709890928797) (lf 123709890928797)) (lf 17114816699)) (node (node (lf 51131384602653) (lf 1035944475614822484) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341791) (lf 1071964475467087940) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 8781695121958818873412) (lf 15369789603) (lf 15369789603)) (lf 8658067553)) (node (node (lf 11208532131) (lf 954873082366558232) (lf 11208532131) (lf 11208532131)) (node (lf 127557309112518) (lf 13153894442) (lf 127557309112518) (lf 127557309112518)) (lf 136904835899561) (lf 3391797)) (node (node (lf 129754989961380) (lf 900818892795314216) (lf 129754989961380) (lf 129754989961380)) (node (lf 7852433477) (lf 8117288046444081840142) (lf 7852433477) (lf 7852433477)) (lf 13577380159482921549904) (lf 3375481))) (node (node (node (lf 10403111059) (lf 1135014320024813612) (lf 10403111059) (lf 10403111059)) (node (lf 1126004373065261234) (lf 13960110160) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664121374) (lf 8117414159328276348964) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768189)) (node (node (lf 18144022454287) (lf 1035953271707844708) (lf 18144022454287) (lf 18144022454287)) (node (lf 8657575997) (lf 9529802766) (lf 8657575997) (lf 8657575997)) (node (lf 130307497681093) (lf 8560289163674697580624) (lf 130307497681093) (lf 130307497681093)) (lf 141303956119745)) (node (node (lf 125906229469349) (lf 6420178592157042720796) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 130854501072956) (lf 1925339) (lf 1925339)) (lf 16846282987) (lf 3293509)) (node (node (lf 385065) (lf 9150593959243499175976) (lf 385065) (lf 385065)) (node (lf 1108007568553951430) (lf 8781587005880947834894) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1859763) (lf 702645109250031640)))) (node (node (node (node (lf 1335431) (lf 878304192388087836) (lf 1335431) (lf 1335431)) (node (lf 1098981675319574692) (lf 8265096203806836424750) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8255152219) (lf 8117504225823265783834) (lf 8255152219) (lf 8255152219)) (lf 16443547829)) (node (node (lf 10738671766) (lf 1116999922052169780) (lf 10738671766) (lf 10738671766)) (node (lf 68723570810909) (lf 936847139119169562) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338081) (lf 1071964470836232234) (lf 6510338081) (lf 6510338081)) (lf 2089087)) (node (node (lf 53328528793625) (lf 6198817661073102192664) (lf 53328528793625) (lf 53328528793625)) (node (lf 1859779) (lf 127553684439066) (lf 1859779) (lf 1859779)) (lf 61029942616135) (lf 3178773)) (node (node (lf 128105521160357) (lf 7822194192156302082076) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448519) (lf 129756331606096) (lf 14027448519) (lf 14027448519)) (lf 7449927727) (lf 3178845))) (node (node (node (lf 13356032135) (lf 963877533244899358) (lf 13356032135) (lf 13356032135)) (node (lf 2023575) (lf 1117010368754810966) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 1153009474127347744) (lf 68725718556701) (lf 68725718556701)) (lf 1121531563521933496)) (node (node (lf 981886983952629915) (lf 1144021520621748288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996946589) (lf 1112496872717058108) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490641) (lf 8117504248913009967172) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841401)) (node (node (lf 10805813401) (lf 8264916047727113371672) (lf 10805813401) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 11006197796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7047274537) (lf 3277089)) (node (node (lf 33538124898341) (lf 9150611967044938924060) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839167571) (lf 140753327095916) (lf 5839167571) (lf 5839167571)) (lf 909417) (lf 3539301))) (node (node (node (lf 13892706439) (lf 1135014319756378152) (lf 13892706439) (lf 13892706439)) (node (lf 12416524441) (lf 12013797408) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 8707863089876363362336) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2072701)) (node (node (lf 103914654638235) (lf 1008923970718318603) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575611) (lf 1112516664597741638) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 9445804930211334963268) (lf 1876069) (lf 1876069)) (lf 8658034753)) (node (node (lf 1351717) (lf 1135017067461705752) (lf 1351717) (lf 1351717)) (node (lf 876611) (lf 14898937898) (lf 876611) (lf 876611)) (lf 1117020816129425576) (lf 3506491)) (node (node (lf 7449468971) (lf 7822284270745919422504) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785989) (lf 882783596853936142) (lf 121510330785989) (lf 121510330785989)) (lf 111830139851395718072385586) (lf 3539321))) (node (node (node (lf 5704491033) (lf 878307492130979886) (lf 5704491033) (lf 5704491033)) (node (lf 1548349) (lf 14765416540) (lf 1548349) (lf 1548349)) (node (lf 140202833862863) (lf 8191237164420267802660) (lf 140202833862863) (lf 140202833862863)) (lf 141304224719085)) (node (node (lf 52228882915343) (lf 1117019164512288870) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788228421268288241696) (lf 114358739402766) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 130307766132933) (lf 9445795929609149972560) (lf 130307766132933) (lf 130307766132933)) (lf 1157564758855778496)) (node (node (lf 8412526040113757855906) (lf 7895918118056491204636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15906513101) (lf 120959433146436) (lf 15906513101) (lf 15906513101)) (lf 8389501029) (lf 3260743)) (node (node (lf 532525) (lf 900815594528817196) (lf 532525) (lf 532525)) (node (lf 9076798001593970114710) (lf 9445732842930482954254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389599349) (lf 878297595049787416))))) (node (node (node (node (node (lf 155655) (lf 954870333587488792) (lf 155655) (lf 155655)) (node (lf 1482931) (lf 9297969755648862617644) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 9445453626350655242266) (lf 6510272537) (lf 6510272537)) (lf 8389566549)) (node (node (lf 10182981059645553131524) (lf 1116999921649516590) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 33539064504365) (lf 15839158380) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 9445669804630327558180) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224522429)) (node (node (lf 122606218076303) (lf 1144052856904466556) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620231151800) (lf 130851414065166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134706081079493) (lf 8707908158857985982556) (lf 134706081079493) (lf 134706081079493)) (lf 3260675)) (node (node (lf 6912548903) (lf 7084306414808068325404) (lf 6912548903) (lf 6912548903)) (node (lf 15906611405) (lf 140750642741316) (lf 15906611405) (lf 15906611405)) (lf 130307900350637) (lf 3260747))) (node (node (node (lf 873787397950718084) (lf 1008913529384468508) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1515687) (lf 8412580087702768582708) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 8781641055673546145818) (lf 16846135515) (lf 16846135515)) (lf 2040055)) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 846775147242684452) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838173) (lf 1071977664975962154) (lf 8657838173) (lf 8657838173)) (lf 115457138711701987074490430)) (node (node (lf 10625612834976808796184) (lf 7822131139562495524888) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 125908377215173) (lf 10737762336) (lf 125908377215173) (lf 125908377215173)) (lf 128108608413863) (lf 3326229)) (node (node (lf 127555698237604) (lf 900818891990007836) (lf 127555698237604) (lf 127555698237604)) (node (lf 13893165199) (lf 129757136912476) (lf 13893165199) (lf 13893165199)) (lf 140203773485231) (lf 3342685))) (node (node (node (lf 1286277) (lf 878297596123529256) (lf 1286277) (lf 1286277)) (node (lf 4362543129) (lf 9150548947436481200212) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 8560172043696106668064) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8523833403)) (node (node (lf 33537319477275) (lf 126457260564582) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401697948) (lf 936856486645727300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564941984) (lf 8560280149878373056580) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023808577)) (node (node (lf 12953329817) (lf 8264925054926368129048) (lf 12953329817) (lf 12953329817)) (node (lf 128106595147973) (lf 120957285662756) (lf 128106595147973) (lf 128106595147973)) (lf 136904835916005) (lf 3162411)) (node (node (lf 7315365933) (lf 8265006123018195828766) (lf 7315365933) (lf 7315365933)) (node (lf 14430134419) (lf 7674539167076483022862) (lf 14430134419) (lf 14430134419)) (lf 8657936465) (lf 3285391))) (node (node (node (lf 1712271) (lf 878307491996762156) (lf 1712271) (lf 1712271)) (node (lf 33539064422427) (lf 2023466) (lf 33539064422427) (lf 33539064422427)) (node (lf 9298167940976408625308) (lf 9445804910420125663264) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 114852675792889672658419804)) (node (node (lf 12684894365) (lf 1135024766928781398) (lf 12684894365) (lf 12684894365)) (node (lf 12819325087) (lf 1112516666074136668) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 9445723866517553774662) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304359002305)) (node (node (lf 88253503491431971867082756) (lf 8412679151501408124952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794253) (lf 107764756545596) (lf 1794253) (lf 1794253)) (lf 7315742763) (lf 3375425)) (node (node (lf 130854635823270) (lf 1008916278968844328) (lf 130854635823270) (lf 130854635823270)) (node (lf 134154714497220) (lf 8117450176030667472910) (lf 134154714497220) (lf 134154714497220)) (lf 2007219) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 1035935126880305176) (lf 548899) (lf 548899)) (node (lf 1482805) (lf 900825490133614636) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 7231970438291049119770) (lf 8120868889) (lf 8120868889)) (lf 16712114405)) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860061) (lf 17181335680) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371950412022486253726) (lf 9445804912619148918820) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139104127525053)) (node (node (lf 8191210140627843104910) (lf 6641530511643681980440) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1153027620096901280) (lf 10335109146) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9003074085041039229124) (lf 8781713156148537688168) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3547567)) (node (node (lf 11745419427) (lf 9150341751067296202780) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 127556637229126) (lf 6376005711) (lf 6376005711)) (lf 1135037413930598572) (lf 3211601))) (node (node (node (lf 1351813) (lf 1144021518205829148) (lf 1351813) (lf 1351813)) (node (lf 1466535) (lf 8412580091001303466042) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 8781695098869074690074) (lf 14967070875) (lf 14967070875)) (lf 2039929)) (node (node (lf 85232590831888008332066826) (lf 954870336271843392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021021) (lf 1153019921904435236) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313249) (lf 8560172059089269456956) (lf 70925010313249) (lf 70925010313249)) (lf 141304358887615)) (node (node (lf 10625756967207516209176) (lf 7822176175558769311768) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630279) (lf 114359947362336) (lf 1630279) (lf 1630279)) (lf 9076870068535266394278) (lf 3277083)) (node (node (lf 90068884532267570048622602) (lf 900822190524940316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8781650092566125265038) (lf 129757271130206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144045712696983726) (lf 3318163))) (node (node (node (lf 1171471) (lf 109964250382376) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 9298276029010826690656) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 8117504229121800667168) (lf 139103053766813) (lf 139103053766813)) (lf 16980598971)) (node (node (lf 51131384569883) (lf 963886881576763476) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592315) (lf 1112516664463523908) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 8707863109667572662340) (lf 6913040483) (lf 6913040483)) (lf 8658067577)) (node (node (lf 1335331) (lf 8264979098121896673304) (lf 1335331) (lf 1335331)) (node (lf 114362699792580) (lf 130852890460196) (lf 114362699792580) (lf 114362699792580)) (lf 136904835915945) (lf 3326251)) (node (node (lf 130304812884133) (lf 6641611585233067819048) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241820741) (lf 6936696425724523053070) (lf 6241820741) (lf 6241820741)) (lf 1056873) (lf 3391859))) (node (node (node (lf 1204243) (lf 1026927928967725100) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 13289021510) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 936838887815594020) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792886373586534460)) (node (node (lf 990895282853224602) (lf 1117015865977405536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 84671925010446) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 8560280156475442823248) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751841)) (node (node (lf 125905424130211) (lf 9150593950447406153752) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925327) (lf 122058407919676) (lf 1925327) (lf 1925327)) (lf 15906726115) (lf 3195205)) (node (node (lf 3154485289) (lf 1135017068535447592) (lf 3154485289) (lf 3154485289)) (node (lf 6376054855) (lf 8781532962685419290638) (lf 6376054855) (lf 6376054855)) (lf 2056403) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 878296495806578716) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424759972) (lf 7822284274044454305838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549304248956256280) (lf 8191237158922709663770) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980549845)) (node (node (lf 14429642887) (lf 1008913530995081268) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 1044933529370951694) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690051105) (lf 990899676335603754) (lf 53332690051105) (lf 53332690051105)) (lf 9445872513899808129212)) (node (node (lf 35736342749213) (lf 7895909108658213191704) (lf 35736342749213) (lf 35736342749213)) (node (lf 1614019) (lf 114359544709146) (lf 1614019) (lf 1614019)) (lf 9003074083391570215076) (lf 3260687)) (node (node (lf 1384489) (lf 6862963500321660567580) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 120960238452816) (lf 5302181903) (lf 5302181903)) (lf 1135037413527748780) (lf 3211609))) (node (node (node (lf 4764852231) (lf 878307491057238046) (lf 4764852231) (lf 4764852231)) (node (lf 2023615) (lf 9298167925027583557696) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 7231862355198526914592) (lf 1810525) (lf 1810525)) (lf 1153058410315284712)) (node (node (lf 102815008792731) (lf 1035935129564659776) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557073053) (lf 114361222430762) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025212113) (lf 8117459212916736180292) (lf 123710025212113) (lf 123710025212113)) (lf 9445881521099733975230)) (node (node (lf 10805829785) (lf 6641602569237720039448) (lf 10805829785) (lf 10805829785)) (node (lf 118210990497927) (lf 129753110380576) (lf 118210990497927) (lf 118210990497927)) (lf 7047274597) (lf 3178785)) (node (node (lf 3020251173) (lf 954873082634993692) (lf 3020251173) (lf 3020251173)) (node (lf 14027448521) (lf 130857453863016) (lf 14027448521) (lf 14027448521)) (lf 9372022478413690945710) (lf 3391845))) (node (node (node (lf 9961593105864873598986) (lf 1026927928699289640) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12953526441) (lf 16577052686) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218701) (lf 9445669802431304302624) (lf 139103322218701) (lf 139103322218701)) (lf 16846250171)) (node (node (lf 6241624093) (lf 1117009268907638868) (lf 6241624093) (lf 6241624093)) (node (lf 8523341883) (lf 1112519962998456388) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 9445777908613570691140) (lf 15504007331) (lf 15504007331)) (lf 8658067521)) (node (node (lf 15235063971) (lf 963880281621315608) (lf 15235063971) (lf 15235063971)) (node (lf 127557309112516) (lf 13288128554) (lf 127557309112516) (lf 127557309112516)) (lf 128108474212521) (lf 3473717)) (node (node (lf 1433647) (lf 7084387486198430908456) (lf 1433647) (lf 1433647)) (node (lf 696389) (lf 738668407033200654) (lf 696389) (lf 696389)) (lf 1007733) (lf 3408249))) (node (node (node (lf 14161240211) (lf 1144021519279570988) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 13959618640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 7305793448880598712356) (lf 123710025195735) (lf 123710025195735)) (lf 139105067180253)) (node (node (lf 34636831121435) (lf 1117018065000661092) (lf 34636831121435) (lf 34636831121435)) (node (lf 70922862567457) (lf 103363622961166) (lf 70922862567457) (lf 70922862567457)) (node (lf 130307497681061) (lf 8707863116264642429008) (lf 130307497681061) (lf 130307497681061)) (lf 1157564759124410592)) (node (node (lf 125905424130181) (lf 6641539521041959993372) (lf 125905424130181) (lf 125905424130181)) (node (lf 1053962173398220994) (lf 140750105870396) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1126030764565946594) (lf 3162439)) (node (node (lf 532527) (lf 9298167911833444024360) (lf 532527) (lf 532527)) (node (lf 1108007568553951382) (lf 8560280120191559106574) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1728691) (lf 878287699444989976)))) (node (node (node (node (lf 1597575) (lf 878307490923020316) (lf 1597575) (lf 1597575)) (node (lf 417831) (lf 7084387492795500675124) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 8191291202118238208026) (lf 6241869851) (lf 6241869851)) (lf 16443416757)) (node (node (lf 101165808427158) (lf 1135014320561684532) (lf 101165808427158) (lf 101165808427158)) (node (lf 95507501207548606221221916) (lf 1112503467505221658) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329681) (lf 1153030364848504874) (lf 70925010329681) (lf 70925010329681)) (lf 70927023726687)) (node (node (lf 53330676293663) (lf 6346391613663047041048) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 129752707727386) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798886) (lf 3195157)) (node (node (lf 101166412513444) (lf 6641611578635998052380) (lf 101166412513444) (lf 101166412513444)) (node (lf 14966989007) (lf 130855843250256) (lf 14966989007) (lf 14966989007)) (lf 8523735087) (lf 3195229))) (node (node (node (lf 891803995751956615) (lf 1008913529518686238) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 9076653869361316282518) (lf 1117015866312949856) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 7231970441589584003104) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1153058410315186360)) (node (node (lf 981886983818403986) (lf 116561655914580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100905971885) (lf 990895284127760444) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490593) (lf 8560226106682844512324) (lf 141302345490593) (lf 141302345490593)) (lf 8658083965)) (node (node (lf 123705863938201) (lf 9371720692151699734552) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486430125394151096454) (lf 103365099356196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121032805) (lf 3326241)) (node (node (lf 59926403964965) (lf 6420241643651337650206) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430150867) (lf 140753461313646) (lf 14430150867) (lf 14430150867)) (lf 8657952849) (lf 3359079))) (node (node (node (lf 11745353871) (lf 1144021519011135528) (lf 11745353871) (lf 11745353871)) (node (lf 16711622825) (lf 16577200160) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 8781650066171335786528) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889492573)) (node (node (lf 121506840682651) (lf 1008923977362178134) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 990906279244038224) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 8560226107782356140102) (lf 59930430971941) (lf 59930430971941)) (lf 70926620958785)) (node (node (lf 29140078370853) (lf 7896161310237346398232) (lf 29140078370853) (lf 29140078370853)) (node (lf 876635) (lf 15570108458) (lf 876635) (lf 876635)) (lf 1117020816129196200) (lf 3178813)) (node (node (lf 7449468943) (lf 7896071247040891846696) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206597) (lf 936826793187688462) (lf 134705007206597) (lf 134705007206597)) (lf 2023669) (lf 3187075))) (node (node (node (lf 5704687641) (lf 109964250431534) (lf 5704687641) (lf 5704687641)) (node (lf 35738222026805) (lf 14899634270) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862815) (lf 8707745998485074772004) (lf 140202833862815) (lf 140202833862815)) (lf 141304224719069)) (node (node (lf 88521357615255) (lf 1135033563021803622) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691421857) (lf 120955809267726) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307766132901) (lf 8560289170271767347292) (lf 130307766132901) (lf 130307766132901)) (lf 1157563659344150720)) (node (node (lf 8412490009117514285188) (lf 8264852999531353325596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712333) (lf 122058944790596) (lf 1712333) (lf 1712333)) (lf 7315693613) (lf 3342663)) (node (node (lf 532521) (lf 7822203208151649861676) (lf 532521) (lf 532521)) (node (lf 6510272597) (lf 8707908115977032499214) (lf 6510272597) (lf 6510272597)) (lf 8121131109) (lf 878300893584719896))))))
set_option maxRecDepth 524288 in
private def p24597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ea63f287ce8f371f943f147998fca1eda3b0c7af0ec11e263e3879a8e0b1f4c38247878fa61e623bdc7d30ef51c1e3ef87068e031f7c38047858fbe1ea22eec7d10bb90d863c383608f071e141b047818f060d823acc78906c11c1e3c0836084431d6411040118e0e0042381c70300211c3638680108e131c2400847058e0a0042380c701002134a61cb80411a51362e3138d8a9b2b0b646ca4d738c5635ca6ccc3c71b3107ae31481ea9adf097c6b74d578c56355a6a4c6271a9125a6313896886870c641a1433b86320cea359c6290d6509ee104827a84f3082413c46b58c521ad231ec6270c7918e631386388c6f189c31b4329862e0ca235cc6290d7101e610680788433081c10c45318c5614c268cc62b1a3114ce31585328a5b18ac2964d178c56345a297c62b0a5d0d0618c8340867b0c6419e44db863a136a196c31706590cae18b832a82b7082c0ad43f58c5a0fd21fec62d07f90fde31683f687f718b41fd4e09862e38224eec55513b918fe18b863e9c1300cc1c083df0a1a0cb2703c3a506ed313e2138c4e8f931ebc3e44e0589e214042fc41858cca110a0bec19d047d005e0c2801702f9380e30a86989c030f0421a4c4f884a17e260ec70b0e611cae3f0872a980b307406780d51809307662780c71839357612b83048f3f35743cf4dff8e7204ba608c0c5182137f60b981a29bf70c6c1bb4df9862e00cc1954cb5995a197c65a47a38f461f1c3b94df78846117a6e7c6530d6d1d1e6e787469beb1abc0f185b29be70b846f9811083e7211443381f310c109de10482769be708a41824d89890a0bac6c44df18e7a049a6f7c22703cd1f0e3ec87c29bdb0efc2fc47cf8f9e17726f5cb1704ce2d626f4cd270ebd379e1e984409bcb12a42204de3813604ba6f0c4411bbf36dc3c74ddd87da10526eac3811ba91c7e3f0871e9bb70de41a583ba9bb308d41824dd5862e375422e4dd787be0f746e44dd587be0f746e54d7f8c5a35fa6e9c09b0105374637d86f704b60c121fcc4850c5a02541fc47218fa61c826e7c7df0ed937360c581e684eb082413a47298e521f7c39b4d918846364239fc7650e7d372e6e483769afb18b46be4dc98aea15cc2fc4dc785e604aa6e2c4231b6635842454dc380460dda340c4bf0d01370635685b29b7f193c13a4dbd863a17e26ddc25906090a8615087470fbe1d7a6dcc6a90b651cf63e3873c9b6f1f843cf4db58c5a0fe26d9c4230d5a12e42454db18c2e1a4a6d7c317070a00c4282832a9b5b18b4314848e9b5718b431484848e5f1f1c39746818d5a122a33ac6750d0217e26d4c1e50b6d369e1b483630a4616b26d2c20d0416009a62cc4a509663162682c523068e0cfa67dc359088133b66768cfb093212946824cfb99da33cc2498cfa99db126c25884a719d9368e00a8da1871601326cfc1871a2936761c2804c891b09740514489891a0db42444d9b86de0dd42434d9981220fda6aac62905d2355235bc6290d6d365e156864f0d25365632186230d7e167c3514d93840e094c10c4d918976118a3c5c78b06c1363e3b7878e8c77189c31d43e38c4e0f8a6c6c1e5032a16b23e2c7e10f8934be3138d2e9b1709846974d89812a0422136c205015209b26c3c20504d91fae11482250211027e112809e8ecf1d9c3f4c7eb0fd1361621080fd015d360e11a830c9b031c4c3b7c7e10edd0f8e2ac83e29aff02546bec3bf07f135ee11c81089af31dec3e987148eb71fac3ad4d7785d607926bac2ab13bd35ce0c685309ae313bc2fc4d6f8c4e155431c4d538c4e354a6b6c18b03c935ae2f786949ad30bb42d84d6785c60c1a6b2c0cd1805358e30a8694843b081c10e4d618c921a4a6afc207049e0862087c7550fad042e0858235021d35763f087389ab717b434847698c321a52387c70f0ed13566171830c9aaf134429847558fca1d526aac6550d6d1efe3f587be9aa7183431c47cb8f9a1f2a6a8c61d0435353e10486290caa17e210bc207042d086e103821a84d7081413541eb8c921ad20f4c1e9046607aa6a6c93d0afe25b24f1c7730e471f1c39149d7877e0f9a34dc42901751a5e34d85e10d2d274e4c389d30512275a4efc2090c9e09e24eec6270c1e25a2139c20904e51466315819109ae14ba289c9e313be10044ee430f8bc217bc1f240a58a26178c28c409d814a08a404e430b861e08941854d4b8c36143a68fc25d03491dc63e9877092df08cc18347978ede1f843cb463f8062347a19fc319067d0fae31383e384be18fa0d3c3e30bca0faa0d1c1a3044e069a4b4c25f0c79258e6a5896312d20ffc4b74d4b92be2594200896092bf1014205895e9a93183c31b41ad808a06b26a3c7df0e8d351612783089a871f1c3d14d418626138c191474d8626138c01683228e171c2c3a64d3f8ada0dda69ec02d06260c8c0b58d3b8eea1d163d787449a7310ac2fc4d378ada16423a4c7e10e9134d60ef80549a47348c3a44d33885e0dda698c56903ba06b2697c60d0c75015602080549a5b00b40cc84e102d134ae12c830c8eef1f7c3bb4d29806e0152690c2ef0c923482388c7df0e21349e3ef87289a4b1cac691c7e10e253486314847f0dca1ada0bbc3ad00c505be0b78177004d347e1c2832a9a3b096468dc147014516a631485a91a3306542994d17831a14ba274c537099e13a268ac4cf0a3d) (q (ReplayFast.packedGroup 6 0x28ca792c02b06413ac60cc8b4c9b030dd41b3858c9a53180c7584a438a8a14f45214a4d8c5618a42d64a4980760cfa523c371046200fc6d24a459b0234a2520c54d0c79258e73d87cd9a4a1f323dcc9630f722904203840314912906523840d14991ee620787b9081229124f4c9e90a82151452049e993da14fc4f44f2387420eea790c0f1090d38b678f8ed88f43110471687a09e3f1e3c78ec76f1c2d119e01b821288c311841b384669e370bac0f34f19894a0ed278bc0df0d353c566df808705161112713c41f1c4d3c4e3d184448ec71d8c3d3457b8afa15ec7744f118e661e9a787c3210f461102786c56703613c2e25283cf076a363c19049698026006c21480e3017e1a6c026846305ce0ab43db45978ab225a22c7c58f06d2165a784c1950a5d193621780bc831f009c6d2818f047d192e325864d06ed04de09b805f02210b6616c83329e0f004c00e81829e0b07740d74f03862e0e041bb4f01871203a422f4eff8c8e361a77ec607087a19aa77dc64306650bf616982fc85a30b4417e4ef98ada164a77bc6490d6d3bd61be83ba9de7108c1d483769de30dd42c84eef8852117a776c4b91c513bae21480be9c530ea47144ee986c2350c21f4ee78c4e15720a7c14f0e0539d62cb85910c9639d2772c4fd1a6d3a8670e841b1d413b8e34184c308c63b861ba858c9dbf15c42b783df07ba17e276ec1510e053b6e38d87949db312b41da416982a205a276bc77b0f213b566ef84468f03107c3c047538e221d4a741c4b908c535060048e828e8f00b43a38d409da710bc0884ed18ada16ca75fc61d1d7d36be1a38dae9d9f0d5431f4d2d805a34b2766cd3b02d13b2e1e78de50f460c82764c42d085613d2763c02d09c60c92762c41f1bc93b0e01b839700a53b0638d8e829d7f05e410b4ebd8d5a16b275dc1e913453ae60ef80569d6f159c0dd81ac9d6b159c0d64e7f817e39fc05d4d35873634d2759c3d91c2e1e8c71d4eb1848a1882757c23903cd278e03889e29d5b118c22f86170c9617e24f1c02b13c53a5e0388e969d571e6c3344ea9806e36cc3bf871b12bd3a9e18785769d4b03ec24b8e8c9d4710cc21884f589ea141c2fc4ea19a860d82198c3ff066137961e78de49d3f064426b815a8f2f0c843cb84149c2b107c74b84971a4e385274ec6150a2137766ee834293c70f5c74389e306411c9e39387a69d370f1c6da4e3b892e38ea74cc377017e195c13a4e9781f210840574db3872a36ca74ace7706ed3a4e20f80f5015e1ca40944e25883e03d471280ae9ba70f4c6e94e919a46015a293c3190a4d3a3e07d849d1d1b3a0c745c1291d131cf438b4e8787ae374a741c3991d053a1603880829d0703ec0294e818ada34ca73fc2e70f6d1f861d287e09cfb0e2c0e8802f009934b669687450eea38d2293c56d1c0d0d0629383409cc3184c7304e7b873203f402b4e798986118a73bc5711ceb15bc2fc4e73870e1642738c61d043939be0bd817f0a120862736c21303ae146c2d84e6b8cba10fa734c3ef0661383e2b481511c1d399e62785f90ae20dda732c23503d5398e18b838306ed39761c18e5c9a6315b46984e4f8732393a730c2550c75397e010817e9cbb142c6fc4e5b84aa086272cc2131af234a272bc4310bf139561c3858d1ca71a246fdc677189e37ec2fc4e5185ca1eda727c0fd00a5393633e85f89c970e1c341858c9c9300cc285832c9ae313ec6b84e4789a214ba722c1db1a51390e371869486c70d8c1b785909c8319742224e3f877e0fda71ec41f016538ee20d84409c3b106c70e4e39864238de3bb876c9c6b13841914e338706141c2ca8617065938c630b86949c5f165422d832c9c5b1dc470b4da78d5a369a715c771064138a635684849c4f01c406680ae8127023c04980269c4b1cbc38b80529c4705440d64e218a460cea70fc76d083e1c1a70ec493088134ce1d48d329c37186c288478b83b61e2c38980548f171d24020856703b61e0400781ac8e1b159c0a8870d0f15386600283209c2f00ac706474f8e9e06b270ac79d0881384e3b683208e9f1d3c3c54e1186ea16b2279c15709e5383e0f081ac9c1b0f3c1904e0b82aa009a6fac35f0885371627c850d0bf11a0621786809b830f641924dbf883e36e603880b29b6714741094d9f87ae0c826c2c3ef0fbd34c61d285230b6134561d2833c89e713cc29084da9a0b0e9c01c80628cab076c0d742e98caa0ba413a495f83be34a23f2c0fd0f9a1f8e00380528fc3148c19f47df806e0cc23ecc3a91b891f4e1d68df48fa315d46dc47cf87523702340c3a90d011f360218d848f8f18946cf47bb8c3e0f9a3dcc41112bd06ae02281aa836301140d846a78c4a345228fc6250a3d0c861898320836701140d941af808a06ba319c0451a610c96189832486470c4c19146218c4218ca352c6230d491a8e31186a68d43188c35043338c461a8a05ac043016902b602180ac8167010c05940b1808602c2109c315066502be02180ae80af010402b42038406084a028c04100a1014e020805286630c5419847b7841236fa3d9c3a51a091dae1d48db28ea31dac3a845dd8fb21772110c7d904411d963ec87b88e1b1d9438647638eca1d8a3a7c7650e9d1cce3b287328e4f1d94393471b8eca1c6a3c0c7e10f011c0e3f087028e871f843a147358f661cd23d7c7cd0f75) (ReplayFast.packedGroup 6 0x388a1b0c41f019e0d82805c5c30ba2343a804c02102f5401e0638dc6a00b1e3c801c76f1f253f9e1d38fe6a0032d647ffc1c50ace1c2c3a2816903ea388a743ce87018619327fec41f1ff91e7e097879f088d3ff606484409ff7006c07180590d353dce1c48f7282570bec251812a830b1e740c2419b85e60844151417d833605f27fcc0e3085211927fbc0d1025d11ce07c842108e538ee06983d91c753fd60718ff3885202f27f8cead06ed3fbe17083049c0f0e247034e5f802a397a7f6c2070416060a7f5c01b01813fa61b383750b253f9e315862d00720d0a3d0c3d90f413f9624a84ab17653f8e59d84ab16613f860a88ecc9ccf0e1c7334fc99f923cb27efc42101f202c27eec20d041202fa7edc1f50355395e2198e569fb30d9c1ba85949faf186410c4fd586ae0cfa7e9c019004a05ea7e8c5e10bda14527e7c6851ded3b9e3158ee681d70e1c34780eb1b213e5e30a85149f270f5c7924d8f9b1e0e3a766c02d1d9905b6014816c9c4b03247124e9381923a4a748c1e11d213dde0dc8f769d830e5c7604969871225a2771c3871dc53a1e0158e869c2b032470a410f848a043a7b1c41f1ec5003e3678f92801b003c0064d85872e3612523c22f148d04de17581369b8300ac6e04f918a6e3e5a7c1c2451f21119e1cb84669e930b5c7c14eff873e3d22520c611148136fe16b8efe8d03040c34047c7819a36fa29cc5390f8d3dd61c48f749abf0acc6af4f8f856a3e3a7e6c6ef1b153d0e0188f429e530e1479444f38ae613ca6ccc62d1b3135be3078d6e9efb0e1c7be40178432005a7e5c31906ed381e2148e069f93363c1914fc78852037c2314fc585be07b27e1c4b31e553f0638287149f7f18742874d699ad216b27dec3911e1536760188d9c9f7713041dd4fb9885203942324eb381a63aca7dbc103085e037405d4083800e1ce438f80829f6b15b42d84fb389fe05fa130c2610c753ec63c78faf87223c6251fcf2d147e3a5a7d6c3a306ed38761e78e1c8897112c1bb438f871e12541da4f2d871e3cb27d5c41b08853ea61bb8dbd863636f27d3c1d10b21278e06289e29d2f031474b4fa583a21652742c0c51d09372e18b83dd0892372a7d1c5cb16d53e861a585051bf13e7e1c1834b09fa0caa7cec441071e1e4e6a187929c930e0c7244eef87123bba766cecd06453a361c88ed89ca30efc1fa45b581f63a32156c2ad1ca116be2da836f0b5d043e7c8810f1a51382e18c803d1c1539a61c98e688b57169c2d583769f3719143354f998c0a19142be86689f2f06242ce86a68a8717fc2a1824b0c413e5630885968e131d143844f938bfa15143104f918c06080a7c7c24f1f1b186410b4f8b8de2096c6974f8581d63e127c4c6430d493e1e172827a9a8f0b942d943eb9cc20fac0c047678ece0b42059cd471a4e06bc0d5835f001602ca748c39b1d22383a7c2c68708c53e0e32386a48fc30d243f04f8184aa184c10b4f7f872e1cba6afc61f1abd3df634785929ef70c6418d8f369ef31b8c6974d6784b61bac6b34f77883e099c7b18c1d1e093cfe15b830a99633cfc6584f7581da3da27b9c0e300993cd679a84e69ee305443194f6f8d1a17e27b5c423073e3daa7b6c039004d3dae25b848a9ed300bc7b445b786e616da7b4c1cd00993d9e3948e269e0b15a47824f658472067a6efc1b7193536ce04d812886bb377c221435b8c26364a00ec01d0a320cfa02ac0371b661dfc38d839b00a900361ad800d06ba3d8c13387310e1606c27b1c267019e02ca7b0c0f502561ce439b872b0e22015c0288359000e02ba07fc07501fe02ea7afc1db00a93d7628484f70bf13bc61b38ef09eb70d5c1ce83529eb30eb401c8529067d3d5e0a18e7c9b8710cc1388dc28fbf0e5c3ef4f558a1213dc6274df986f237e27a9c56d070e3bcc6e783769cdb13fc1c5875983a234da397c0370e221ddc7368054842b05fc00b8157042a17e21b0c0430ace070413383610eb21cbc38580b300163c32760cd85006e3b043bf4f21883e0324057418581aa125c20d81848fbf1ddc38880370fbe014c1f68f209ea31e8c21f4f4f877e02541fb4f4d89fe163a7a5c379068a0ca27a4c37d097a0eea7a3c61707c93d16342858e8d43190c3504341807a0d027a1c38506513bbe0718eee9e8304f404e4f3f8372326a4cac2110386265279cc1470139288e1718f38934b1cf43c9c7930769252e4d2894b00fa01ec511494b92962442703c3191c0d3cf6108890e9297252c04089509e7700e41d3833c9c430e947104f3984b20c2279bc08d1b69027e11a809e9e6b1e643eb4dc39b8602fa799c38106593cc61c68f2f89660ed2796c4a1076926c61cb87de934b24444d2807f13613cae1c883b49e5300c41964dc588a6185c34846b988fe0bbc35c4a43871203b40264a1587ee1ee24f6cdc5133300cc1964997932e27b44ca827f133127b64cb82830512280a4f5ca4313da14ec4f54a0d871e12641da4a018a4616c40f2803907ee0d0a4cbc99714020a4c5044a079e522854503827f14193ca67948a090516280a794c285052a2802793c39100a91f96693871107321f9251fc72f0f2505b60cc821102d928f62778c4e94770244013495b8c5618a42db49598cfe186c230495792ae28ec4ac840512b528ee2048407147d255e51d8957082228f2519c29d0512))) (q (ReplayFast.packedGroup 6 0xec4036811d0022082c1068783071625d44cb8027006a00e402d805d14ca29ac5378a61036e05441c6802d04260c8c26e8d3720c9084e3ba876d0e161ddc31982131516146c7da4997844608bc08e819f002208b4118820706d60dcc52e8a6114ca29ac0a881b7005a34b4422886310d208fc3d581630a923f2453f85d320ca3af45474975876201b43c1811d008e265c5308a65036e25d24cbc22d0446082410382c505961a141864975845a088c1048207060a265c5344783802225d208ec011076208bc111820b040e00bc3c1811d1b4a01b402c89b5030605ec0d284ff12e926d61168223060a082410681d1009606b455980b915462aec54d89ad85e626b208ec78300220ec408e81d106e208b41118305009601b47ee81ad15462a6c55d80c705e6207a08ec011005e082c1d8822f0446081c0c1817b034a01b427f811c8f0700bc103820b039a05ec0c1822f0446069427f80110f0525d61d8811c8f070ec4036811d835a172c5684011845e088c10582070062047400881cd030605ec28281a48e1b012c4ba469981c23b4a221cd232019004608e801103a6172c543401187620474746803500620e146ce8a4314c2030c070806d007229f45328a5d095a0544022802914b229bc20f8071062a0e3400887050e1a350c3c18a870886158c32e8592823b26d408e85cb1581047652e89b5045a088c1828e8d076201b402c85cb0d3104564e5811d022a26ca4e5c9530232244234cc2f30be2179c1048207157206e44e5804b140e282434c826720ce2a824e5c209041a02e44d68aa09343012c4d049b594ca29741168223060a29a417989b520e629824dac1b920e63a341d8822f045a088c1188209040e067c4e989cb033208fc27e8a27142628bc144804b1369272e10482071395274e0dc8209040e01b402c8a031397272c02589d2940706e41048207041a058c5018a1f0096099c05c8a58952f174454b5073806207448374e8d862e00c46d240af82a200a405747e38fc61e3474650718f1a3f0a3f1c7111a4e1f8a769c22d0462082410680b91da63f72837c20b040e142c0c1506d842206f4502506b870e149a833c0e320cd41a607290669b43074c6d0506788523f72832c5c31515399e27d8e66a0c71cdc09447b181aa1ec2830c61d0bf1400e8018738947b13ec51e505f820e018a81ac38720693fae341858e9e1b05448068f0d03ae098c7f580628f63199422347ad8c320872239c4731d2d1cce26985770bc21442239c4730e661ec23d5c86302c621ba0b5c2a5017d02be108816a800f0fbc07c84730842031c3d587ad0e561dec00380aea09307048244f97863a0d941b985931f2e16427d4c6770d1216247d44d6b8bca35aa2cac44f0b2940d634790349edf1a1c81a45858cf63dba0d8c58508b902c630d83e10be61452056c0ad0162002c1af81b0a0bb14dc2334f219a9617cc1f347e381ea1f8c790503f871a0ed2003c0071cd13f2e03b83e69c6f38dc7c94f5b9eb63f2c1a94fe5873e12dc81f449f9fca2e8c24f8baaa0b702ec05f810104ea1edc2b8858ca0b30dd42324e379c6e36126fbc4b71bed415e34783870b29415617185b2a0a70b9c088472f872e0ea43975051840e082c0bd504f81e23b0a826c0770bf1412e697863b0c221192824c2671e1a002c05650478dde3982822c43506ed410e2918e21149216b46b483f70bde1ada70fc3990e0d2a0e70f8e16847f2a14541823e9c5738ac3a545af8c5216ba21fc41b087d41061038209058940fe21187dea07b0cd43dc503b8c4e18a437e50398e2a1dec6c2503786f61304791503588520394231503387b22ea2817c37b1f753eae8178464892f125c7d5503184ce02ca817c687099540b617d812ea057185428b41ad80ca06b2813c76d1f253c161338f049e23409c7888e26a053385c3d19027883e0f640668440a04b07742b481510e9d3f8627081b71fc1401e33280cf08853fee0c581a09fbf0b7c1834a0da00a28321d9c2df03cd06b61d981ac98af0bd462b4de58cca1e7a394c0c71fbe1ca480345658a920d0a1cac565072a1c1a6cfc3d71d0906b65ce81ad0f2f16ec5cf41ad805606b23b1c3ef118106b61d68b2f063e1d8c1ac81ad17320e4c24e8b8900721e5c81241ad9b3e1dcc6a18de5035a2e5a6f2c0d31bc91d8e7fd8b2f0ec62e6424e831316b201142b38d9f0eda1dcc383873d08362e5c7ba8b6b20030bcc7fbc09b1fed3fee5a2874d09c640043ba4763875a0c4c5ac80450ace367c3b68707083206b45cb84a9083e172458b8ba1020e1ab43cb848e835b2d640dd89e3162e041c7fd81ad02ed0a8e3b182a28f2f0fb43cb46578cae09e2812c33d0686148c1ab50238a560d0a7efc2671fbd40861c68f0a935b099c06389aca03f031c09743b38766406a80ec5c31671406e2e58b369d07108c74143b38b960ecc797c5c317750ece80285d107662ed23e0c05f0b5d0ece79783ad071a2e4401c852306860fb41d987968f531ea43e08538a03313a435387bf0f693a1e7ff87748e8f1d1c8064e198eda38623cbc09b0f2d06b60eb856700560f5c19087750ee61c2c39181ad035e002c1318e869d5f08d4757501785c20adc18250158d5a12e437e5013840e082c0c0479780560f5c3cb5011805a3c2a807c38d096640141da500781f2401a806c567037e) (q (ReplayFast.packedGroup 6 0xf041f2445187be1142864c37906960caa863c3571e75387e33c85f888af010470f444b88ae112a168c11705a1095612d8638802f095400b42618c22098272dc6131cb528ee30982550435025e04b8a3a8eaf1ebc3ab50c59cfa0e242858e491dbe116c7d24e2d879638b2861c45307c13a4e0388e92a18317dc1f250bf87721ee285ec7390e6e36dc3888cfb99f6014a85dc0c501ea24227cbc37b1f2d3f5601c83a71fa942e61a2863e9e4f348c7934e238e92388a85bca9503b62ada221c1db0886391274ac5071d2942d62408dcea1670c9c0d350b1863a0dcc85550af86360c5c1b2846307d142b632d8dbca1570c5c1b285930a2d346e68d8f7ca1530b7c18650a785c61ada852c2e30dd60c32851c6531a7117ae2f583e4a1431c4438e4d6581a6359284fc37f009942761b88026a13741ec1864cad87060cb2136c2d504d9208641080268b6f0dac2db42d98b3e0b6262cc38b0b19126624c8c58980732b46018c43018e3052656ccad181e032461f4c0381aa033c601509981ae2daa811c03d074a408a82cc36506e2117a5e1c0c91785005e30980171f01346e1b49058996b094c68d46618cc232d45b946618cc61984664509789ba14fc42d854111ed10ee21e843b11a142562f082189ecb172c2dd8cc2866b0cd46da49bb8cca035c1ec89ba9e37062c78d4ed784ba3d9424649b19dae26c2384c1510e1205a2831c0c501ea1f9483150939a4e1cdc6d950918aea0dda20ac7870829423e0168fbc9bb712f46ed41b187123b7c0d88f28810703ec74780831b6542361cb89b11cb20fb41ba8e28a11735a477b508988524202843c6371a9218342c6508581f63ae2785c3910eda1dc438887770f223b0c4d8846d076905c60b8866c8ca317fc29f8620894f19443594359879e0d64785449b894e3c3a209c3ef0936104a822c18b03d934fe1d68d3e9dab12b476a8ed88c07180c6948eab9d561f5a604cb4703322e9226fc4e309be331a003c393000d1f166388c0904ce31aa2f6c5f30bda10d22c1cdb70f8a160a26cc02502b617cc2f684d92089420618c9080a10703ec07a8c2aa1030e741bb507f8a9e35ca19ccd99004e0ce404b83faa0fb058c5a5507b846608940cf4c399cda30e274ac3171d923a523f1c3910fc50e562b683a91cc5061620d8395030941e601b8e8ea0ef0f4c4b050179dbe3ca2530cdc914c1402e1ba8f7e9f2f12dc723c39f0775301e30b89d682ef078c0bb466f87860f0405f466d84a23e322ebc66d0bae19ba514cc3d04ce301a512c5471c8d270e5148a2508e2270a7b8c14d060939ae5b88199167d28de3638a3694ff0e1c7354247848e29fa780c3171f2d3a6e2e5900a826704cc80b4dcb89763c0254bc1b71ee1055e27b81568497019c0d6413787162a5a007c24b001d022e04581368123024474d4ae5847e2b92500c3a5140111462288dca8e9f01143a74215a0260852756c3751d591e2e0dd878aa0eb19441bb496380e203344b1506f83b6388a832c09b082d379e2528de6a05b1aa42d650258c360f92806c2e909113c062118f00a00b40147e14fe188da2dba72cc0370d5a0ea42d985ad03ae146c72c4e79872239e21cac3150729399e2778e669fbb00c44ba415782ae14a45344fc99ad207927dac5ad1ad2373a7d6c2fb16ed178e2f985e307c93c8e1a58f229edb0d247914eb987363ae26f8cdf10e2d01d60188f9e807700ec03a833d012a1a6a71fca491c7d3c7678e8cd30b9e336a78ec5c90b8a335a78bc2ed0d69356e30a8d5b0a2d3b4e1fd8956946f1af43628a369d4b08c42fb83f68403076c1008f5e9b6712746d94e2781a63a92692c0fd1c4e34947614e7989320ed476b8d849cd71a0c73c4e2d89ba3ca26facf291b3a162c2324dd79e5216341e58e6a9aff10bc18c8fac8367348c0d94d2d83a6290a560c013007a391c1954ab982063c5a550c1db00ad2a6e7a18a999bae298254bc1d30d0a3be23afc4bd1e45135e0708f688167099c059875f053d06460c884d70a612a3e07a8ec28b0737d42c14a8b836e409253fc11b05a11ea631284cf0f5129f61be859294df17dc2f383e094d315bc26d4a65884638a46bf876a94c30c5c1c08ef288fb11f423c8376945f069c4ce4a27870e1a0c77c4a1f895e40b2509c3c7012201e2503c6110c7526d617182dd0cb5265e01c83a7067d08fe11f899714d518ce0738e7c847f2a1c4cb823f041726d427f820b040e18ca4dac22f04460694503463383a239f40238182847f298483285d30ba200b4547823f14de0e342b683b10bce17dc1f3834f1e160f5c5068a7d117e26d453f423f844608c4116822f047e15b41d28632941306647f04a078416081c01781d102f5280e065898487b70f6c80c49d38416083418c8f6c939715b44dac3871de526b678e8712932f265c5434783841208343c14997932e00c4746804f045e08b41118231007e25d42e8823e932f00c44cb8a99045e08c4746803f152e25d61c18974932f0194008497589fa0d1c195478381ba02e2319c22f045a17dc11886328ea70e0c27e858c84031d4c10046338a463af4500435986b23c3a109c033039e41ba08ec38d1c5901762c58516802300441d8822d04460824036805d0092012c02c8a5914ba29ac0d681d3060a29a44d68a6480b3082410680b91fba01641b88da480bb) (ReplayFast.packedGroup 6 0x335e2be88b496470a5c3a682b3189a2ef45bb81c710ce012c40f8cd713be228c51480c71645335e14b874d056631345de8b77038e219c025881f1176449414e827304f2223c1129094993f2ddc0258c6186e2008c40f829d21c622ea281c86703762d92159c37306e20d94012801906163da40e682b3054e0aec7e9818304ae0c3411b822d05c6437c32d85031b79316e12b909a989b1d3489c83650632327c5bb84d71eea092c6268b9516462eac5848071072e00dc7124c4da2720a5c1b8836b063231345858c5b15e2349470b902918c21db424887de993f0a5c643c2f316751d3689c8b51177a00b4271874d0eea3ffc5b24c6783322d42625c8570a8a23da61ecc3d10ce0a1c4474c3d850209fc4314c3986e60dac600c62b046e08ec3148da895db170c57685cb0ba20a5c008837306e20d9418e831706d630046258cd719ba336c8728c3916ee0c2c0e182f310ce321c4564c018b862bb42e5829700220dcc1b88365063a0dac18c8c01189a33ac8728c3916ee0c2c61e81c305e6342c64f8e551f52012c0a884dd1176207c14e8d3c9803172c2e18c01187233f46894c398b862bb42e8829700220ec418b831921ca2ddc1858c3905e622b46338350991f07ec4334c67852e00442e18aed21ca0c2c5bb85d118720bcc456837306e20d9418e836b18c6323c6338c879a16012c72a8fa90a92449417485d898cf0dcc1b2859110ce155c632c1fb1099318e1b9836509fe3e9a61ccc631872319a600c38d052e321c6328c011a16404462d4d0b852e00442e18aed21ca0c2c5bb85d106e60dc41b5802305e622b4025881f018e03546148d0d1a1202fc73f82e918b215242ec4c01871a172c2e183b1052e0dcc1b58c0098cb321c1c685c315da172c14b801107620dcc1b58c3d180331940d68d131a16300476c8f7f0f1930f614b837306ca43942c88b77061613740e1886705e6439c61e4c878b862bb42e585d1052e00441b98365063a0c6c1b58d751a26344472a8c871ae219dc2c94d7582ba170c576829700220dcc1b2831d06d633f472a8c871e023be427d8dfa99fb172c14b83b106e60dac63281ad18023dfc8384c87805a170c576829700220dcc18e836b1caa137419187710f220d941b583711f5240fc248804b08c52bb61b9836b15d90a5e14b806516110a5e03583170632416c29a835119fa0a5c0d18c870332213a67ec06b0ba2171467e4c878ba2321a14bc1d11cfa21a406d80e702822ddc4568281052e0a4445288cb1aea224282dd13b20b644c45df8b511cda2ee2898d13d0b962ef282dd137227a172c5de913d0b9608fc82d913b177d416e89c802d06e60dc41b2831d06d6008c7bf8a4d0eda43941918b7709ba34dc72a804b20b644c289ec06b174144ee03585c3174144e618b8b86a26f0c645ca4aed949a2bb289ac8c307fe1034899c8c11ef620124fac40d081e27d2898cb2317561c8e0658722a25f234489688d68e4700ac391512d86360c642088405100e3cdc467512b862e069a894c6150a1d449e1f7849311bd449640f88a3051e22ea848c3ab085a424274ac3831d29360e1148d82814308c411180a0a24710a48354e89883e03346f34dc78ada0e842d94053872600dc07d80531d12371a003c49d000d083610680771eb935fe1fb8d7f1b6944861d0911f832a355c2d64f5187b23d446e0511d875216b2789cf131b8109563788254a23710ac7ae5119885a3d725f7d0f917dd445e11985311ad11f0e764838306551e2e1cc841b0f151a9e1a38e20843f133c3e185dd043e1a9a88ac6490c1a1b8c34946a1844a089c02f813503da11a42cc86a08ca3091432844398daa10e2889c2df2223051c6dd4f21839a36723abc61b1e41175e44486d3110d080e101875709d110e621c85d6a21f178c70d510d9c3618fa701c58b1c05442e1e183c11cfd442615f8170a20f108c23151058fee10344114c43810201f43ff4c1583a6092c6b28c43018a3052881c25b0c7534ae0a38d2aa203093c15883069fdf1fac7f741958b5a06542d950ff8706142c2c850fd832214c418e80268bb315b42d644df9992137c63d44ed8ce21632275c4eb0bb213b287dc02d02d143e60ed81df193943de8768d3ea1eb2c3c54b8b2094b7296c52c8ee30ba62c8a771ca7f147a3b8a7f8cc4f1fe1294e316862b067529462e5823e8d3f1a7c51cca5114a61b4c51c50f38066382428284f31e6643c662783dd1b923c0a877c37d0b2104d61148225022102de1128229026a02dc0864d1b8d1e346a876c42506da399a764cec9072943ae1278257030143a6159804ca1cf05440ff8ecca1cb0dcc1b281d30d16164a871ce7f13bd20a6416857d105140b61b9831d06360dac2818549205a17e2870c61707c13c56338867d1b79350e2a385ac93670f8c456468b8cf21a2c6de477385e612b44d9472380e2107c1ec8e170eda1dcc69387231a863c526d8c64b1b61437e1198225034943761c4804ca1b706242d086a6a1b30b8408850878ada0df48434f8588463e1222bc41b08ad434621780ba8e1300a403887089f3b125420d8f9ca0170ea43b6900b21a1435e1e2848108691ad637586b4a1ab095c0c5819ea1a7013c03650d18eda1dc43ef8791092240fa867c39f08560dda70fc37d09f6387c2c9452b86fa34da19fc03d0a560cfa866c6172197)))) (q (q (ReplayFast.packedGroup 6 0x23bc09f82f511ad04fe03f8081102220ac09f809c8a0706a42818c2880d3140c0d48c2903d616842a781310af206a418b831b0c520bb43248d71045e33740f282fb00d22a8a2a7c503109a07ac0d4854f10f630a22a7c50303d6213409881a905da3bdc2a7887b1171153e18b831b0db622cc23d88b1080222bc17ac617218507ae28185a1035219b42818d0d035104c62818131109a07dc42341318a0616840d481310cb621f40f582f50bad07ae0d486cb111618a41b9836b0d1608b40f585b10dba153c443465b8262140c2d081a906e60c5c1b586b90cb630a4313868b0b662acc0ee8ad48cb70c5c00f836b0c52196c34580631566076c549465b8af20dcc18b836b0c520bbc34585b1045e196c66e42ef85de07aa35cc5030b4206a418b801f06d630e417a819d00c61af441989030dbe1b1c47886b9120d20ce0d48cfd0da61b0435c89048d7b06a445d88b90d7a1b4445e86b9116504c628185a1035204c4336cb2305eb0dcc1b285550b1906765f790f903ba2f72098c1a90a0604c410482e90f6e193c11b8dbd0c1a30a2098c19d0cda06a42d0850306ca0c5c00c88331452013409882f51aea30fc17d886685eb30f417a88a2945306a451481a9062e324466a887d0ba6076c5b5806717c133560d486dd03ee221c43dc25f1a5d20ce3368371062e007c1b580230182018c66a8a2919222f8460781db10f620cc054804b103128a617a8a2899ab0c5c66a8d211aea30f44518291111935d664881b718e1348643385b78dba21ca0cec5a1033a13fc01280190b6e07447eb818298c71b744154ab585ea0bec61f465b863a0dac18c85330aa23b446908ef48b6f13fc1b983650b19140e2d0837306e20d9418d85b704ae2ad432d8307046e08b417182dd0a0530e61b9836506d616c42a5858c8cb7318c2d085b7156a30e4152825703520dcc1b88365063635d4186822d05c6140e32d85029aeb0dcc1b2858d0aaa342a631c1a9062e0dac31586290bb2170456b4c3986e60d942c94ab58b6e095c2d081a918c60c1c15c8cd506e60d942c884ff156a1a2c117819e956b0c5c3148aab156a06dc61c4cd586e60d942aa859098c7318c12b8233033d16de2db885f19aa06a43618f8b10b5337611f8ac68b6f16dc66a8317003218a417183070d160ae45599051155206dc42245b799aa06a4115822304b61a2c42d830b0db616da66ac1a910ba1b3c35f86d510b6217c42a825b029a42922d0c1a90b42335466e825b04ae354e6c6885c99bb06a45918cdd1a1b213436b885c99ab16846ba8ceb062e2b3456781a906e60d9418e836b1ca61a2c65782f50b8233542d686490ed238c4686884d111e22bc12e807f1005343612b82591092214403f87f899fb1b4c36c88ee8c7301fc42845a19aea18e42d04c99995e06e464c4639835233ac18b8acd159e1a2c65782f506d60d9418e83731ca6354c31c88b90b8230a436d8cd50c9222cc68686b71c6211ec4578401116118e6675831703520dcc1b58fdf0b62170466a45a19aea06a41b983650c72164c2c68c65164636a41198cfd0b4136a60a6830c8b6f053442a45a190b20c5c00f836b05be0b8c170884710be16dc03185a117dd35d618e83191ae614c41138d7510ba06a431c8d8d8d9e216a6bac51b19d60c5c5668acf03521a2c6ba8caf05ea34f26bac31d063218ac298868b12df089c4b74d3d863a0c6445b8d731099344e23d83f49a2323f429f88f49a1b0dcc18e836b0632445a685c14d18c933f60b981a099d7173c0d44cdd84be18e2562c6290c9236f228ec31706322b1428e8ad68baf175c43e4cdb8c1e145264fc8870d9e222231cc37306ca354c31c860f0b19321e0d487691f0231824dac37306e2096c4da830898cb319447786cf11e1319e41686cf1055319636a86db120531863248c28989b225c36688a0987321dc3618872985330a436586dd120930a645e86c311712c8e57688bb0d9e22e2576c6dd0dae240a558c6dd11dd2abe3958749209129f6464840511811d3640284111191140e6b8858c85cb14ec29e885a8567063429942978c3206020d4caed17420a5c1b9836500320acc17281a90616074c6d082bb0b250b96159829705ca074c15742e5856644e400c82e51a5a0dcc1b28317063616442c9861507d207f41eb886a85cb0a5c157cc8716ed06a6159837306ca0c6c0d48b77055e318c281820905ca219c87785930c9e35c40e18ab085cb140c15982af18c606a41b9836b05d2327c447874d109a07d443e806703d20b946c6474d8cda094475f8c588a0706a45bb88a30a061d344268a29809605c6451881f224a0a240b8888e8e9b0acc451850303522ddc14b837106ca0dac01181f510fa019c02581e9103e02fc8928c39051228a444780c701aa081c7d48c288a070acc1578c6303522ddc1b9836510ce164c61e866d18c90abe0d48b7705660dcc1b2850310ce0abc45185911e0230f40fd81751099140e15981d1034621346338bb8855f0824159837306ca0c6c4338a7d0c9e16447808f5d03f608ac11d81a5109906a615983730032074c6d081a9055e29f20d4c2b303a6219c03388a316ca06dc0d4887d03d230e4872820b155d0ace14b8c4d177a1d341598b23039a140a591c2970e9a0acc5de8c4d06e2008c5bb81c710ce012c59180bf1cfe318445d888f02f2) (q (ReplayFast.packedGroup 6 0xf8c42e45b783fe05822d0c16109bf1b5c0d443eb82c20af421d806903520fac18e831708b2137c81588eb0dbe23da26fc6d30dc223aa1f5c16103520fac36b88f887d706a403481610da62bb20b0c19700d206a418e831707d6058428b80a50c2a16820b0c197116a0fac15e843b032e01a40d4831709be22ec591857d18fe16dc426816302c2223c41288668b6f065c4d944df88b222cc36486db117a22e4076911487d710ec012801909be16dc1f582c10586060a2dbc5b707d7065c26f81a916460fac730884687d7009400c83ea8b6f0af421d819700d206a422c88b30d921b6c45e91151171137e15e843b032e01a40d484df0b6e116430a8693116619243e2c6c9117916de0cb806903520c5c2d08f1c89bf10ec07682bd8876065c03481a9004a00642db82bd11761a5c16082c309be05ec0c186151ade20ca26fc197057a22ec03486970586219c160888f062e356c45a81650d790af60cb806903520c5c43c82bd014a22d426f865f19a614dc2a08d3c857b0c5c0d4806910f220bc33081970f8a1b4c45a8881109a058c0b082bc9103156445647c5835219743e242bd90ce0af44474879835219740cb8b230cba39840cb8069062e3c74423c1a9004a00642d088ad0ab206022dbc1a90dae16da417cc7f0cbe31ea336c31b0632344a2dbc43b032e01a40d48025003219b4417869705820b0c2db81830c2a20ce63086908b6f01a434b82c3035216dc18b86bd038a377a35ec3170d7a31fa417c66d03521f160cb8b228db3187428b466d887619b436c854f0f8a209615e8f808f8b153c3e2889f00d21b4c47c831710ba058c63d882504c20f4c46c4825862e0c6c412861107c12096409807f11b11b4e18e83170da5153e034831d062e2094307854f0a1d209601280191cc206043e2c3e311951b6633681fd10e91b4e30785168cdb06a4365866c8d7b06ec635466d887601a434b82c10586009400c860d0cda060c3488649062e21dc45088fb0afe1af2336c31d062e143c28b85551fa5196e37081a88877065c03481a9103e10ec32d882b0cda1b64366882d105e183432486908cdb196c415866d1cc2206a336c8270cb620ac21d831706361b4c3fb87c5105a18341f4866c8f8b083c32d882b0876065c40f806903520c7418b831b0cba1b04330882f058e353c308866c8da7196c4158197103e06a47e686d71059196e0cb881f0b731b740d4443b832e207c0d48c63032e207c0d4843b0dc2209a21dc197103e10ec7e687f708a6208c1b8836506360c6482582291b6a100c412443b83520dc41b28317063620b423286d3105607ae30883e6832f196c0a6865b028207ac034837106ca0c5c18d843b0d2e065c22f443b8cb606a4632825b03d601a41b9831706d601ac6b38fdf0b6616e20f5c65b00d206a41b883650f8a0ac415b82b9028e053463284630ff207ac21d8c4311b110ee18b843b0b9233223fcc3710c2242ba3e2c2590cb50a5e01280190c2a0a5a15ac2b51a891eae1b9836b0b8f0b7c82a45b98f56171c2dc8cc28f5733042df8cd88d7b059463f46b98afa21ba336c07f1045196e03481a906e20c5c011830b0cb63cfc15282b9017e19b4186825b18ce172462480c5183519b61b98317003e0dac16f82e305c216cc031819d11161afc444465b80d206a41b9831d062e007c1b583190cb60c3411982df05c60b842d98063033a14cc44588850b36172466c465b861606a412d82570d72354c32d866d03de327a35cc36500320aec026466d861600641128227148619b403381e48cb7196c43a466d8352096c2668c648cb71b3c439425986ca006412c4639a12e312a281c365062e0c6460a8d651ed231ec64b8be7196e110c66441978c2e0f9a034cceb00d20c5c5c0413185be37bc854406982620dcc1b280690b1a13ec881819683d74414413419780d20dcc1b285930262074c0d48c65029a0c2a034c13106ca00640cb81eb00d208ac111868b061609660a0804c80d304c403481a903f607d443988610db642a40a6886c83d7065c034813104b607ec0fa886103d63f7a0cbc1311f1604c415c896f00d2065c2c58ee703520dcc1b2831d004a00641b583190aba09642998ed105be3f7c880822321d6394c31c850311f61b0c47b4503862e0c6c0b18c7b07a643842814639913a1b0c450450391ae1b0c46d425980d2065c2c58ee702620ae41b98365063a0dac18c82e30c9216a48808307044609647298e3103ea21e43fe807f110104c631c81eb0262140c0d4837306ca16842c645038c7233ac0d48317159e2b343458503164518e60988069032e0c5c31c88670cb619b46ba81c3037231aa336c02500323eca32dc1310c72219c6758317193118e6098806903520dcc1b2831d062e07440fa887d009618e4447865b0b1a2c8c30785a10a29196e1b883170046162c1568e7f116a228c0b187c48c7306a41b9831d06d6081c7c08b231852162c64386291ca9175e0548c0e82bf1eac0af81611131168645685531645153e2a988ca8a070dcc1b2831d062e164c2c681cf19b507ae18b8a6b14da1a2a09fc40111bd04c60ff806983d601a4306862706e60d9418e831706360dac6978e611b16088c12f87f91ca621241f0863880d3153c0f581310b4206a41b98365063a0c6403485030b5216442ae91090dba0c5c18d889d0dc2) (ReplayFast.packedGroup 6 0x198620183ff10150b0e16180d9117517c61b98365063a0c5c2f8860f02e6164c287465b8c261ae443a46138b0215fc47c446d88da23a22cec59d120118262cd88848be30c7418b8cda857f124415f45d7881644b2276c57109d916e60dc8f048b6f0c6c867450389723e1223dd073218910ee31490a287d70e2c7d24165813605921f1c39f1bb50da61d08ef4867f0dec6fb430987063b9212ac60d04a90bfe1d2833e81b3197406c42e18716375a136c3971cb106fe0df8f0c84c30e948214259808a2a2a121c3691d59080e1c08df4830f034c6e9416d897229920b2c02b1b3d05860e1816c82930c7418c907e81b306a40a480d918c905160d6806c81b305240a281a907d60584171862902ca0364034830b061a088c1dc806d21ca092a0b2c14911921b3c0d441618d9e24120a4c14504b6189c06c83eb063a0c640a489b5061208b411982e305ba1eac6de8e61114222ac29985fb0c1e0a2c46683e3030d05260a4814504b603641f5837306d609f40b0826107c615342a98e610c7617ec2f0818705c61ad485485b082bf057c42b884902ca21120c3c85f120223ec450857d0486058c101416187d623340a2825b01b242920a4c0d9028a096c0d483eb214a09b20a2c2c3035205242db82c3028a223c30481a9115a09841f185530a6a153442688b5116e058c0c3857d0b8240620a5c0fd1615051673085b681b30b0c0a281a901b2052636a88b281b3051416180d903d60fac45e866d1162052445784031005051606c8259028a07ac0a58e6100fb05843ff881b00fa224a0b0c161104601fc3fb425981b20fac1b8831b06d60c6412c8235045a0b8c17082dd0a060bfc47988ab1086122c30983fd114223a41458fe084b3096406c825b060e0adc88087f903521b5432d882684db1b5447940d9835210ec36883eb058616e445e88b301b2355423d88b10812052440140d9835210ec36882c30b7222cc09d82c30b7206a421d86d11166044c0a182c3106e228c3228317103e449413680a90eba1cd406c8437087a069c45745b99a1606a221dc3eb058622e448282e30876440412c443b858622e444e843b102201ec0a0882a88770b0c0a388b887d706a41f5843a8a070dcc1b8823705ba42b226fc31706361eea21dc6c30d7e240a1f5c1a903d60fac35f88d887d70f5c03442c583d622fa161c1a915da137c46583e3055707fc42e41eb862e0c6c0f54261862e0c641dc834c832f0c5c18d861f07d10586621889300f6201a034c31702c2030c15585f10b7201a43628197034e0b0a0cbc1a900d2065c0b085b90d82227c130807b1025098615580690b72227c0b082610d8d065e0b082ab0b72065c447807b0102200c13088ae80d317c40cb81a900d20b1415fc54f0f8901a603482ab0c4e0c7418d83eb057e01a422982ab1f9a16e40b081970352030c18b8ab512950b1603485b905560584061837106ca117c44b826100f6202a15fc069055618342dc862702c2030c0cb837106ca0c7418d8fcd08a604ec82582231b7a161432780c300460dc405d8317129610ec2eb888d00f62002034c2ab0c1a16e42f881610186065c03481a906e60d9418b831b06d61a5c3488dc30c9e0b141f48503057e052416186cb12950afe18b831b055618341f481610b720afc32dc8970102234215fc31706360aac30683e902c216e40cb865b057d17c62dc81970dae17c444788bb05560584061806903520c7418b831b0d8a19841638d4f0c221b4a36bc2ab02c2030c034837106ca18343248ac50d22088c82545f183521b5c0b085b9055617c4130889f0d8f020446c45f18b72058426f85f08d8b0dc41b28317063607ac23245f1902601ec44f45b99cc20aaa15fc6d3111d0af618b831b07cd0aae0d4819716460584061806903520dc401182bd0b72081c30c82ab017e2b1436286c70be222ac1038619158a030c1b283170032013415f85d7156a04ec42146c5840e186456281610186065c03481a906ca006445e86c51166013415f86971b26114c401840f115d1b7e30b831706360f822dcc1970b72223c36f8317034e22bc207840110063dec45846df835201a40cb8161104a1b7c45e86c51166114c3694825862e172456846df8c9218a46de86170da7020445745d78506175a21dc835010220ea161c8db0102228215ec161032e06a445c86df0586114c46b82bd035205840cb88b90dbe114c46b843b00fa204221dc61901860d941298d931ed2086a155c6190c9e0aac34942c3862e0c6c87080690d2e0584061836500320b0c15f804c8587235c15ec081113905860cb81a908760af40b082c31646116436986df8dc223ba369c1a90dba05822dbcb230351168618e83171f7d0b0e1618161057a10ec03481a90b42116488a854f8dc21b2c47942c382c206a42db82c30dae153a161c2c314760b0c0b082bd0876065c03481a9164606a422c82c10c3235842f842c3832e06a41618b230586058415e843b03521164366c6e1156117c62f888f30d8e23ba2f8c6df0d9a2412161c5a1058610ec15e845902c206a443d86e110a916de31382bd063a0c6c1f5c585044634ba161c5a10c1a10ec15e845907d613740b0806903520c5c2db85f115521a4c161815e8b6f1834313831d062e0c6c2c28dbd222a193c626816318e209fc45386cd115516862d088cb0b6e))) (q (q (ReplayFast.packedGroup 6 0x6a437188c9063a0c5c18c82070412088c11785e7112222940ff81f703fa09fc427887f10d20a742d4810f02ba068402e855a803f003c4618365004a006400f836b004601ec09982e30dce06a41dd808d0412088c452830d060e174c09c81410f062a7441c80a9104104ce03d88cd001e230c36481a90de223241b9836b026621fc2d9859f03ea07c44278869053a0acc88488c71122062469487d50f7e1fa428f85db05b104ce03d800f11861b240d481430de204ca0a1c36500320aec15c804c82770c7418c85990b3634644634133a2261d32046c6e7158a06a430686db119101ee46580d900f61bac00788c30e9a01ec1b5800f06ca0eec171808c814f0ba4452408d86e60d940a38dbb00da06b40e9859280f7003c1b8836b0cda1214460807b118e2334461846b06e60d941b583bb0b5a166c67c8407096620140a38c5e80f72334461866d118211ac1b8836b090a232c1b9836500f60eec2968547118a16342be8cf7080e12cc402814718b901ee53e88c2801f003c09988c900f6029c124824d048a22b4402889109be32d445f808d08022302053c8c9119a1b0c0d4829d004a006400f8023014e22b40a686f304ae232c2fe86430c421f543eb875b0fd21e6c6ca887f05be0c1413e866b0cd2160443482a5056e229441082d7019a361a053c8c9119a1b0c0d4829d063a0c6c17886f90c021f543eb87dd0f7e1d6c3f487550e1e029c13e80b7114a0824327813b112218642fc82370f6d04ee05b88a50c9e09f44668373004a006400f836b00460a4c148882110d211641568e030b6621fc46282b321b6231a05bc27f050222448848868814f0b4c36182fd03ee07f443f886922120ab444888a51f06191c7a4826b1b0e0ccc54b8c1d1d2d01ee007813311920a740128019003e008c0b586bb0dca1bb446588ad0bfa092431087d50fba1d6c387813b04be08a4112825104ba22444028295048e01ec41c882108fe02dc08688a5014e19141678d868277009400c801f0046050c09d882110720a64168429d863a0c6429a853b1ae6231a12fc00f026623240b586ed115a0ad414e825f1a3d0a7614e82b484bf062c12f429d801e04cc464816b0dda22b414e82c503fa21a2162c1731dad0ad609988c9001e05ac37688ad04921b9435d8805056a22fc162829d02662324007816b0dca232c2fe86ed115a092435d85350c421f7438787d70f361f543ad8491063a0c6c30d8d4f114a19141428f9b059e361c1238f10858b232c2fe837306ca0c7418b83191ae6231c29d86210faa1f6c3df87af058a231430d8d4b0a2a05cc2c942c586320c746b988c70afa3e44274887f02ba3fea15ac805081e232214ec31d0632156c2d4825f83ee21fa0b5c1a90dba22b40a682571ab104ce09988cd0dd2036441788ca8267003c12f813311961bbc6974133801e0524463859b0922197406c86bf0c86154437a88c5115a15f4302853705a63bec3f687f10f321e6c3e584e90cd2199c2ea802d05320d62007c84f001e232409988cb01b21bd40b54133801e23247e68805058a411c03f8890801f213c01280190c5e15140078561118a04cc465829d03521b7436188ad119a053417182b51122060483e429d8d761b942a188cd0a5a1f5429c88c6826723142a2837306ca197406c857d0b1a04cc376816b83fe22b2099c8cd0a5a1b4c463859b1a1d003e00781a901b21b7436188cb115a233430a814d05c62b14111830c801f213c31783710636008c18c86bb106a22b40a686f30dda232c46685fd001e190c3ea87d70fd21e6c6ca887f05be0a7425e83f5118207ec43482db1072017c350810b1ee204cc0b542db85b611c47c4429d85be232c0128019003e008c14e86690af216040d6886900961494410861b1dfa22fa292c31d062e143c2af81e50a4a07a214ec8cb029a0dcc1b280250032007c011827d1ee2093c0368891035a0a742c9804b104120d60ff884e8c03188430082f5117d20ce200840f226520be306882b958a209e1118f788a630c7418c8530904b081c30c85f890470a44432440b881644ba408c6490c1a390a405c66d0dbe1982404c8b107fe22ba366c57f1131153e36688b30db622e215fc2bf0a9e22ca09fc6b5225e3dec09f440b91de0ffc472413f881604fa403c8b108d622f21fec3fd10bd200e11582370609200636486c311dd0bd618b831b05e91ffe3738a228ff3185c18b831b08b60fa23fbc6c30db623ca296c31d06321b4c296459d8b3e16721fec3fd08de20c23e2c23b045e3c523d5c8ed080a238a1fec46908d60ff4429475d88d211bc235884107fa239a29cc7bf0b3614e239ac57d11b105e60bc86ca8db30dcc1b2858d1d7e164a36bc6d502c615f444f46d58afa2172369c3730032007c1b580230632065487e85ac8da3036435d831d063215f447b8899021e14d46b985f08d9f14ec43946cb863a0c5c36c46c7863a0c6c1039060816f11fc05b46c58c4e18a437c45f19a22155629b853b11ed15462aa85f085670c7418c82b28a6306342a885308d7308a411c81a48d6b44bc35a840f081a23ba35ac80b0bae2042330c6b51012198440346b58d6a198420388d08d6b237c20688ce88131ad420488df0822239235ac80b10221014404466d86e20c6c1b5831907ea36d404a848a87fb0c6c18c809507f91026204840711dd) (ReplayFast.packedGroup 6 0xb641e6c3e710a10b6610f8281002e02a416183fd0c6a0c5c18d83e705b10af63558db5046236f210fc2bd08ba005c05482c307fa1ba424880b706ca0dcc168858d06360c641e7821f07ea12f425c81ad19ca33c45fc89b1207d087e1ea83cd079e02dc1fe82810a6a0b4400b80a905861aec47388e111d2188c321800f0cce15343f388e30b36087a22ec2bd079602dc140801701520b0c1fe863506ca0dcc168858d0d8a0dc418d83190df611741e78ae91b7a1aac1fa840b916207fc42942bd879e0f2c078825107da02dc00b836506e60b442c6837106d60c6422e848719ca0fbc680429d8502005c05482c307fa18d415e40b7853a02dc16880a919ad02de0ff82d1002e02da14ec01701520a721fec01701520b0c15f800e85b307fc45742d1802e02a41618281001e154c15fc1f90dfd0aee02582c685070dcc1b2859304890a060a3800e83d70dc41b284632255036630d837306ca0c7418b80250032164c8558d4b0aae05ea054c01704a202a41b88365062e036423181a681b3005c0548251050203640f586f705c6012c0a08283062e006452181a685070c6488881f31afa10220f5c1eb01510a0612880a9002e0dcc1b8802500320dac47882811206184412d800f140e29047ca86eb0c7a065c47f885d0cda241c24285ad0aa6227c0c0875d0b3623e40b18c8c8503005c12888f106360c6414188e71e6e0a02141c251002e101447842818822204a120c31b0632120c1fa419786e20d946af8463032d06862be880c815302a400781f9027d02a600b81a10dd6036446c825b05c602a46958240848b0c5c1404241902610344784229862e0c640358350834309440d041f987720ad20d0c00f03420ad20f9c2291bb106a62a9858c834301ac04e866d0cc1027e18e83190be235cc31c40178576005c00783b9013e185c09fc31b063204fc89786b511de0ffc79b88e4813f0aec00b800f07720c6c18c809f03122b141188db5014210220a3c37306e20d9418b8f5a814f1fe409f840a813f0aec00b800f028e0ee405386e70cda102468e809f048a36ea0a3c2bb002e003c1dc80a70dce19b40a38408814f0aec00b800f07720dc418d836b063206a42a781a10c92429c05382411589029e05382bb002e003c1dc81a90a9e068430b868d05a24162053c2bb002e003c1dc81a90a9e1b7c79c86b481470c7418b9128802f3e2c306882b002e06a415d81f3057d005e00b862705760c7418d86ef0d0e028c33a401785760d9416c86ef06d60eec0fc91150c1a0dc43368485014e165c00b828316de0c4440381ff07f90c4645981ff10a90a0e183860d06ca0dac1dd85970dbe19b412e82c5050607fc42542c5901222ca00bc60d05760d9416c86ef06d60eec2cb80a706e207e488a866d090a11b418382c50096005a162c1f90cba0c44012801906320604025815f05a631a45b98c7316de31d4022856707260f3c20d84931dd1029e30681f905760d9416c86ef06d60eec23683070c4e006433982d7014e088c31e855920260b14025815f05a62a9a162c60d06ca0b643778371062e0c6c16242d983f244540d482d904a307cc15d41f9857607e40f9c3b9001d07be0f981ef03fa21320fcc1f90c92094441382d684a309440d481f90c9218a415d854f214e11bc345806b061511be1b8831b06d60c64120c231048204e46da848684a307e43248629014e0c7418d86e70d0619f46a786df04a20b4c1eb804b052622ba128c68303f218a437186851e2a1b7c55f83cf225d07e6237867103f20b5c15d8683014701ac11182310146202a0fcc36b08de1a14128868306e20c6c0c4866d0dbe12140fc8f15047a347450a41f9857601ac0fc446f8352068416c81a888db0c7418b85530a1d117e02582d2860f082432782d685fb1b3443142ed82ba0b3c7c7815e85b720540fa881885b33e2c15f41f984460c120f7c1f903de21f216bc6270c1a36f2169cc3d1146208c44642d182821ffc35a42cf863a0c5c81542938526206c141888c85270a4c13f881c858b0f9c22f4297852e075215dc00f056b0c5c18c834e856701fc3fd42ad847e2ab2155c37106d61aac242429d855622ea14ccc0516d50a0605285a11fa509ae0708da084bf07fc647425d902a07fc40f4251846e08b478a424d83ea07fc43e4249844e08cc7b8408d811a240a123c1f510c1091618e831b046208f433a4241844608b418641a190021fdc48241898a9e1bf40d4416b829a23cc2368842829b053441f846b10790536237847111bd050e441888708221ff209dc37106d619b424241338ac20acc2ad40b78daa215a054cda90585029e18e831b104902362c0887280bb0dc402e407b8bfa0924755862080bb186c857401f8c2a2b12007c01f115a003c461837306d61b840d4805d0df6233437e82d303fe07dc0fe884f10fe21a40a4813b055a44242d688a511223c6c32380b7048220e4199811f0ecd017602e807b003e003c46188ad0dc206a437f903b06d60d941dd8373063a0c6c0ff81f7109e21fc2a882ed0b1a06b482286a90bf2184489a88be80f7007c00788c3115a1b840d486ff11960dac1b283bb06e607fc4278551118a16342be8ae480bb017400f88ad001e230c37081a920760dac1b283bb063a0c6c5628f150cea186444880a704fe3e8c5b9405d801e230c00f88ad0dc2)) (q (ReplayFast.packedGroup 6 0x2942ae807b002e01a435d88731fa6218c1678c7f1a52084406c88750fae21ac3cd843903f221b2052c01f062e003c0468cd300fa01ec00b80690d76155c025887310de218c26785ff1e6a1942046c31700f614d42aa82e5014a05cc36740818aaa14d40ba8dfd05c901f600f800f062e2e0c02ec3170636017403e83e706e60d9430b861b0b1901760078069002e07e402e86710cfa028479c903b1b79017600b81f9001e01a41b983650b261bfc37b82e303a6444200fc08d002e0c5c18c801f0aae0d4a00fc08d0a36005c0078373062e0dac02e8081003e16b41418f6502920ee40878ad502e1007e0078069062e0c6c18c801f0dce08c456185bb1b6a2b543568ac907de102a141c017001e0dcc18b836b0b5a3d941dc8189045319b415c82df22221022040c08d0af2017403d851b002e003c1b9831706d621cc040801f0b5a21dc7b2859b0772043c43681a10bad01760468579063a0c5c02e85170c36027c053419d84be2112053c2b5002d027e00b83b9027d0176172808d0af201ec00b800f00d20c5c02e8873050621147e980810b76097c087902d1eca0ee443681970bad017600b800f00d20dcc18b836b00ba027c7b28a4d205a067202ec017001e01a41dc86ff014e0c0c15b809d00b9029e0078069002e0ee437b86ff05c64444025805d802e0ee402e86b4811b01ec28d8555011a029c32d828d0aba091418b800f195e005c1b88365009608a42318285198d0a3600b82b5002e003c03483b90dee1bfc171806b1ab90a1600783170cca21d4025882d01aa2caa128c619158a0622053c5bb014d067600783170b9632fa053c51b0aaa02340538017056a005c08783b902e3068409f40a7802e003c0348373062e006418d836b0632081c1048231044608bc566809f15aa2aec2ae83b90b5a067c6da86e71fda029c1498170811b005c0078069063a0c5c18d808d0d0e16ec0878675013e0ee40a1ca6f027d043e0078373062e0dac5268ad6811b155428d808d02ba003c034837106ca0c5c011865b021e050c12286ff056e0c0c05f8463188e306466380c91051050e00b800f028601a2087c65b002e003c034810f02870a9415f410f8cb6043c2ae800f00d20dcc18b836b0576095c86a8303033e16c411c824504a2019c246819d0285094600783171ec909160fc8016821f005c007806905620afa046c27d0aaa146c00b800f00d20c5c32d808d1696157408782b10dfe0ee42e58c78821f003c03486bb0da2240c087889e811b073432d407b836a01ec051808d0c260702120c00f062e07140e38c70843f003c0e286bc83830c5c0078b82811b01ec0da80a3001e01a418e8317063602345688ad30cea32c2046c1b5001e0c5c0128019038e06ec0e280a90306023464840a9801e01a418e831706362aa46388aab0ce9028e1b983650b2102360da836500320b04026407b83f601ea040c31d062e00642f390510a2d01ee0da8017001e0dcc18e83170032094405480a300f6179c56690ab0aae414203dc0a9014609440da8017001e01a435d831700f6155c1208cd3014a02340ae8581113e071c087407b8152028c1288017001e01a435d831d062e217442d858103822dcc03d85170d96186c42488510c0602043228815109607e415386fe80f7028c42e858103822dcc007831715a606d403486bb06ca00647e986c70c8201ec874884c8383003c18b80a310ba160456981b5048a005c034831d06360a6c1468849109618743658d4f205a087c42f40a3836a146c00b800f00d20dcc18e831700320c6c1b580a3059e155c828801f0b5a217c2cd8ad719b219d465981c1193902a612881b5002e003c034837306ca0c5c2c980a90aae2b345678f1481530dcc1b281b50b260a0400c80a920a20a12054c51b001e01a41b9831706d6007c78a85ad0152217a142c00f062e2aa40de8ab28503003c0348685062e2aec55e8f1482eb14d4007806906e60d9418e831706360dac17285931e0218543428175050229343698f150dce353c1698aba8503003c03487c50a6a147478a82230349094629a8147828e005a120c61d02ea42c2102c13d08c505262ce86091115005e00b88bf040a005c45f9135001e01a437a88ad0292277441a4149801e01a437788cb0dd21bd4456837306ca1634462857d0482052441a4241919a003c1b9831706d6231c2d6821f8b363362102c833119106860078069062e0c6c30b83e90ce636f200bc31b062e005c1f341338342204a00bc61b0c22005a05bccb907de333a054c59b15ad027e00783170151005e8958205001e0c5c00b8133013e2b3c05b4205801e01a41b2836b1f7504ce00b912b001e01a41b5855b205e18ac05bc00f00d20c5c462857d1196185c3398dbd015329445634017a256003c03483731c960c5c18d831919722324462853f19a604cc0b683f50ec6333a007c251016e005c05482c3001e1bfc2ac8280816f02a41288319063602dc79b829d058a07fc10240b78152005c16182510df602dc14083fd0c6a0d941b982d10b1a1b1418d8319150e36f435583f5053a1982102c251002e217416888570c0a087c41880a9109a0a0416183fd0c6a1aec18e83170636003c37d854d1a9e090442c884b10a6189426782050c8a0a147cc87e70bba0ef41e6421f8502005c05482c307fa18d418b831b043e) (ReplayFast.packedGroup 6 0xa042c00f0ada0e2c69f83ad13960214876852118b2392c84585d8814b18ac2d740a3837a02ba04fc6ad223d02362118eec811706ec59b40898d5a4472042c00f0ada0eb41c390f71ca902060f08f271c1d01fe0e88e5d06120d5203ec0d707b226da03dc18d0a96355a034c115023e046c08b891880bb186c6f640038112000c04240258ba22d2a011c72b1d2d007e0078dcf20ea1ada00cc9e91aae27aa00bc39d06f20d1419e8ac10675003e01180190bf6005c00f800f0af211b418b831b07ce006401288f90c162362012c0190c0e01f2007c00f00d2007c02e86e9004a008c00c85fb0c4e005c1b98365062e01ec5648ccf1b7a1634354855319a216f4666407b803217ec03d405d804a008c00c85fb003e189c00b800f00d20d9418b831b063201741dc8cdd069a36f42a984ed199e12e41f08cc907a2236403ec60511a501760128023003217ec00f8017001e01a41b98365062e1bec09d825b199e06a431e4025804601741b983650b1a0c5c18c800f197211a400c831b07ea0fbc01288e680bb005c00f837306e20d9418b85531eb5009630288e08033091403f8023003e005c007806906e60d9418b81470aa618d42c6808d00f600640128081199e022c011805d062e0c6c1ff87bb0e6a01f2040c36506e6007c00b81470046154c2c6800f06e20c5c18c808107de32e402e8407092612740998cb7040a3102040c00f00d2007c0a386350c4e005c2a9808d00f600646de86410a9a14d401186bb11ce237c47088e3092615f4267866709ce1d943f3401980fe003c18b80190632081c561901315922aa41f7808080f7023400f8627001e01a41b883171c520aac6de807b15a9023600f8627001e01a418d831907ea0af4336407f803e005c18b83190ab20d4a012c023003e189c00b800f00d20dcc1b28317004a006418c85530c6a16340c08dbd055601fc63f8c7718fa0fbc045c8e70afa238203fc00f00d2007c31386351b7a0aac00b8553062e0c6c04083e700fd020644a88e102c6214a03fc36506e6008c2c6800f062e0c6403e86d7016d01f647583ff11a501ee011801f002e003c1b98365062e088c2f3863d0aa616342dd8ad08047007c00b800f00d20dcc18b836b0dc61bbc09d866d028e15342d68023045a08bc56a8ac9029205ac02f81ec8047007c00b81470a9a18342cb800f00d21bbc371866d02760c1c378862706e20c7418b831b00460b5c33a81a10ce6198403d8149011605ac0608cc5182e2dbc067825d06b6117a03dc00f00d2007c1b986e306d6005c0a3854d0b5a1bbc336813b062e0c646658cbb224e334202ec8f10afa23aa00fc01f00ba003c03482450dfd007e02e807b003e0a0403e88b700fe081c104889b04fe22a203fc01f00fa01fc476807b001e01a433e8371062e0dac78a8ac50c5a36ac48088e308d62b2a03fc01f00fa23f403d800f00d215e400b831707720bd466e88d51e2a18b420088e280fb01ec00780690d0615e400b83170c563c5466e83b900fd017603d800f00d20174379868300fa18ac040407d801e01a402e86e7003e240403d86850d061bcc03e808180fe3c5203ec00f06e20c5c1b5862d1b56200c56581390299017603d837306ca164c03e804b00b901f6127837306ca164c15886d880f7007c00b807d028e01ec2ab853110e223d42bf81c080f701f403d801f028e005c2a48859002e15240fd887080f7051c03e800f00d20d9418b8025003215740bf807b0cb631fc0af8081049e027c37b808d05be43a47b8408d801e0c5c046409f862e003c63f831d063216a4046cc9b036e091c422408180fa01ec0a3855d001e01a418e831901021be203dc07d003200940bf81471dce003c034831d062e0c6c03d8ad118fe19d41768b73193606f40ce407b80fa051c7738019004a05fc0078069063a0c6c04682070c323e3c33a821700f6094c17a821f0ff621ac2078872811b01f40a38ee70aba023400c802502fe14d400780690d760c5c18c815f05fa31dc0548aa9013e36f4320864f0ce60b4c63d821f18d621cc3f9887710ca34a414482650faa205c3f481410d4a0ccc0c28c36813f01f400c802502fe057c054827d05fa185c120884510d607d412f886122260aca046c00f00d20c7418c86e7010316a40f7407d814e007c03e88fd002e0ee4476831b06321eac2088f37101d01f6007831700fa2cac03580a680fb005c053800f00d20ee418e831900fa16a40c482290ded01f60898017001e01a41b5853106e60c7418c804b05b6020403e82330a661abc2d940818096029c033862b002e0ee4007806906e60dc41b2831d062e0dac01183190446089c29987cf0fa204d46de80bb01021bfc23183011805020600b85310c56003c034831d063619d414b407d814e005c1dc81130a62012c16d807d01020c4412681231099020615c830480fb005c1dc81eb013d01ee103800f00d2094437f401f814e003c00f807d002e01a41dc86ff032e04fa00fc07d040e146c0078069062e007c04086851e2a08ac5678f8d09fe0364051401f80fa081c30c8ac5003e01ec28d800f06e60c5c1b5808d0b5a334c66c80a502f20366884855c814b166c43b407f862e050a03ec0a500fa0dcc1b2807f0096164a03fc07d0ff201ec025886310d601fc7a087fa814b01f4025851b003e0c5c007808d19a6))))) (q (q (q (ReplayFast.packedGroup 6 0xb660e890fe80070e14256838d1cda141479483cb1db21e3c6db8ffd163e135c04d80d300062dca167c24b05b20b3c09d42d99cda0ec4162424b84962fe47368bf68497092c1d882d900fe341a16cce6d174d092e16b824b19910b5e7368ba485a738b43d842d1823a2faa167c11d17010b160d68b82850709342e5828285832c8426b8b7485070a0c1608b8107620d5472e8e9a858304ec14182c107160e145c142c1871a0ad428289991e5e0f2c0e88e7d018608a476a865d1e990af60dc8b72856b170c5c24109847a08dc0848dac849b093415a82038b960ec4869828300220af416282cf176a00c4160813b1a5a0b445fd8be507de001c5e480e30852080c1ef8e5101a2084410e89a885a300441d88a8501b10b3e09d828305820b1415d8b05075a0aec0a68031071200441d88baf151228fc58f80e308523dcc0bc81d51b920f747d58eee857700441d882ba858b2e045c1801105722be215ec2bd16950b0614b82c0852b0a5472242c18b960704141801107620b046698aeb06aa2a6a160c1c1170607040a6803100222c145448a9b14c20f74799854905820b0e2e98bbc85831ab43e0876a857f3a5c58e412b81a204aa011cb03175a07e479684290f1e008c58e42bd969a2bcc5318084857701b415cc56d010a0eb452642b58b960ac2159c2b31f850ac6126829705610ace76d8a8e85630ac479742a387120a8a158c2b505620acc14182b88167077405942b980220ec42e18683170a2edc1558752856f128439442b38276403c2e18b85176e13f47f542b185720a0c0e9830b02760ec425982b10996170c5c28bbf176e2ec45ba82f709fa0fbc1598f28856300441d882b1057a0adc155c58705563b3a158cb85176e2c1c54684fd202e0ac215cc28302760ec415d8d2d006202745aa834f01360ae215dc283027600441d8830b057612cc26582bf057a0b0427e850706aa2d7c5b8821d20d90b066ce803107123ca4717845b094e3b7c3138a910d3e2a0215fcb63177e2dd417b81b714210aee141801107620aec15e806d051a16fc5dc42bd8b7e2e1a15dcb85176e0a3458342b9836e24e215bc2b100d90a3615883ab08460a3215ac5c3169d0ace7288a3485630e2421183ab02f10aae7948edf054f08ac11d819f1dcd0a8e01884fd1c5e3672146c4fd1b3a3ca476f84551b550936126828c852b06dc0ed8e230e25000e3c787951b6e1c7c39f844700060a54097429d835a336214bc3b121a50a362e58297169a04ec256838d076a1e3c3c887951b6e1c7c3c3873f05190a5e2e58ba685130bcc80f425d81860f2c12e42538752065c132424d8506093414b83b104a60d545c0863f1e860a2428390ca84a704ec256856d071a3b643c78db704a600c427e83090ea60b8465681d30cba106420d83cb072a3b5406a8b6e84a704ec1d8828908320e3476c878f1b6e094c5b380d51bcd0a5e1268283027600441d88297198e2b9c0d18c0906aa00c43e184b3098a279a14bcb7d02760c240e98b6d05e612cc1c683b50f2a1cfc7fb424d85060934114429384220f4c149428d81a60f4c04d8de700063b5420b8a1f083a084430142518b863202126c13b071a3b643c78749049a2d2c1288bb6849b0a3409d838d1db21e3c3a4871f1b6e12b4126803109fa32b41e58ffd052e368407090f4852f0a7454b829716a50a765ba829781aa0844149c09b00050a3609d838d1db21e5439f878f1b6e12b4126803109fa32b41e58ffd161a40041358b3e85130e2c0fc806c850b14845344283a01e04ea140c2f31f5909961d48a4d1a7205e212fc0d50546125a12ec65d1da9094e09b85d3170d094654b8b5e849b2d043c78749170a2a5c5aa424781aa2f0a122c0d501922c42120c0430f0108a62e18ba8801f003c848421f801e3fc210bc00f1b610816007844a8127003c0494097801e025a0fcc00f1a7d07be007833883db003c74041eb801e11f20e0c00f139506f60078e668353003c2d541a1801e3d4a0cec00f1b49065e007864a831f003c779418d801e063a0c4c00f1d3106160078d3282df003c0b74179801e0dda013c00f004d05d67bf876c82e7073c7a64171805640820b5c1bd1c1d058e3e68e4e82bf076c05a414d87be140479441158f52119a07ed0391c8902d6133842101fa39ec389872b0e92045405a413f827e39120a4c78f028f36dc744414387b2110209fc7110f1a3eba09dc0af02730ec40364133894a37847d7411f8ada09b208dc66309560d74795400d805a3b3419181f51489002e2b481dd03723ddc20f800d00161d3a08ac00b0355043e1758d7b03d903061e58f9c815f02bc80e80110762297c060901b01b3003c1c28d3f010a109421384f51d9d030659680af006240740608b0b01b22ca40708da12035036680d800f203a02bc59680c116162cc452f8031070a004469f8e81086210cc59984f5065a0f2c06b8f9c8183030480d81370ba62cea060cb29164e2cc420f838d062a0d8459b80c10ada2cc427e80d90f260b8206cc4a5166102be80e80110762297c59581ad015e0214060c5d1166902be5958b3101822c2c0578b31026e3f8c81440c1801e0e2c7408b331e3e0e3a057c00f164e2ca40dc838b1a7e2cb4595838d07622c2c13380af164a39b40e88351141602de32c8278815f404459840a9879e129478740a78e42) (q (ReplayFast.packedGroup 6 0x1cc2148389076204e40fc806d14fe0b5a09cc0030022038c018906707120ec41978175027601b41d681531eea172c5b982f3013a034404d89111226200c09c835482a7000c008842907120ec4071806d075a05e42b98d9d065e080c0ea85351d9e386c0a9417580ca059e03980808123038c0758090823f00841424073823e01cc2e880030022038c73e857908520cbc1588a7f0ba6170c5df41638852038c0188d2d1b3a39f48338389055601b40bc8091075d047e2e880030022038c03984291cfa0cbc1268a7f071207b42e98bb3006e047c5b241539d3a3ee209fcfcb1cfd047e1818e4481232ae425d81030c9a024480640738b963cbc2e5804f076201b41978003071200440398e79175d01ce55c818f0976040c0488d9a80071744001400d81b601b2001c5cb027e01cc006832f0006036c73e8ba680e717440068011065e000c06d8e7d00ca01cc040c5cb160901ce008832f0006036c0068e7d0b960a72006c5d1065e000c0328073001a2bfa039c5d1065e000c0328073001a172c1768b0480e71744006832f00060194128800d065e000c2e5801101b601940188b0300e62c12006c2e10b96003402785c3051900362e8800c80e715b40a48072801b004406d800d1b3a01040278081174e2d840ea82291c8a01bc3888fb70f1a0e3c5d740818022036c6ce81b50062052408a8ba501022d2a08ac56d00e700c41c284fd0ea60cb430b910b07c90036006838b00e62e0a006c04f02c601cc08a85d3001a04dc08f8baa801b054c00a801102c601cc2b6802b01b6003477c85911cfe13741b681750645054e008816301b6054c026416397060bb45be4153809e01cc0a4800d022b047c5a34073974e0b8c5b0400d836a013c2cc81d5023e00ac0208a7b16b62db40a98e45052a054410880730e261c542b5800d0e861dec272811502cd04e670484f30a0a43c419640b59532372a008c5cb0ba204e40088b1f027e02d4197825d1639004605a832f027604fc008813902c63dd45b9838d013612cc4d2828882c739f4724850b03a2116c2c74139865e02d40b840118ba20042011c56d0b2a07e2008c13f016a058c15983b102720b14008832f0276008c19780630b862eda011c389057207040114139816a04e2159c32f02e317441264163816a0cbc159813a815b06e405640b58b9602d458f85d1027e03a405a8a5b163902d62e880b482a70c5401b81531c8a0c6c5a040b5827e03a41c480b5006201940b88f751cfa2dcc03880cb047e2ed45828a890a0a058c19685c3175e2a645dd417180ca05c4038804304530c545a68b61160a00a40a88e45006e3f020b8c23f00ca03a40b882291606295c77182d78ba62c22114c07100860c5401b8e450e260c6417e8b4a82e301c40188d2d00ca03a457a8b3d16be299c5a9814d1dc6032c108821d16ca058c2588b5d097626aa05ac13f01d20e240b8802f1eea39f403290dd16e606d41148bed1936391469180b4845304fc07481711cfa0194038822882e301940b88071170608a61808153160905c6032822902e209462e18b0682e308a40388043027e03a418a803702e239140a9871306320942114c13f01d208a40e082d195f22834580422980e208fc1148b4b167a054c5558ee30ba6320a114c03700e2010c18a8029060e05c617a8b5e827f0cbc16885cb027e2c6409f8b5b174e05c409f822900ca2bfa114c03102922db418885d104520b5c5a3431180520c5401b829506be0c420b8c13f02e22df2199c0e71e4104fe2e8813e8293039c6d0413f829204fc197800300ca2bba18ec61d1e5105261c681491e31051e0a8802900e2099c7b182110e621d143858fdb02cd04fe0a3813f161d051e0a38fb086371c4c18cc0291db90c5e032813a82e30cbc16885cb02e2019457f8b1900e2054c5ad4311819601c4021815104ce1c143968db882c700dc0b141538056170c01b8041062a391438987150ede1c0c3bd8f25064605440a984670ba20f6a183ce4502a23f02181cd791cd102d60ed8c1b04ce02d42dc8655199e33642b1818e815b03d413380c701590c062e58b6085fb298c77185d316a10bde2e98bbe85eb15e411f8a671dc6174c5b242ed865e000c032811e85cb0e2c2b683ad03f2293420c811d085635c47208c58823f0e3408f8af920222bca08fc38b023e0b8c01b8041062a2d040148e45052a054438987110ad21c0c3c68b8500e20e3c58981ed16fd0b8e4d68e44823f2d5470b85c31e162d8c8058b5c810300dc2e9811f16be02045db411f96be39145dc8711023e1e341c78bac813f0ea404f42e1865e0b462e88002859f2bcc5048af485472d6c5048b46853b3ebc3c687111c8a2d82099c0cf0265094e1d4811d04a61a542908ebc823b0ea408e4297885a05e2146cb63160e04fc5d44063852e018c2e58f2e83cf0eac82f40639c123dd4282802f00220ec423d81d100da08f4115823704763dcc151828d0432079c086836f1e0e018a14bc3b104ba0a0e03685cb0762170c14e425d82763cc47ba84ff03a23fac1408e7d01861e5439f84b31bc5000e12680030505092e07090d08007172c14b8002823b10b42ba817880070e3409d824b000604741678bff0ada39f42858e4904ba0faa167ce6d16090476001813b04960b44736811d17d9000e09d824b059e000c5da82db8ada) (ReplayFast.packedGroup 6 0x2a3c07a871713821cf40dc812b194502160018c51055630ea007c085001d02ae05581aa833704746b88d36810b0e1c0cd8085085207e415640d9870e087430f868908c902160cd82ad00ca02141c3868f03a63be2042c32f000601b41c381f9084e09e45b58a7914ea2c5c5ac80d9010a099c0d1825d06a22762132c49d0e5107fe39e8db283370e1c001819b03da2e6407e82fc833715b41c3818f00062e640a0819a82c334ec0b0412b987604ac65241f783a63df20cdc003162d052e07d814a82ef1a2433b904d1cfd050601b814082d315343dc400f8006003c5cb4115823a0992007c00f02d2066c08a81f702ee00dc1cb804100060c547af8713063201c458b41f7871601642b6800307520474526817903ee10ac5638c131ae2164464a81d306222daa0cdc0591cda07fa08ac05902d239b42b6800303fe434c06d819b192a0c240e98114833700a401b83970082000c18a8f5f03b606dc0a887130e061d2403781ab04c6066c05f41698ada000c1598b17083e05a2159c38b0ada000c0f68b99083605a60b487131c8a2d620b4c3d9071636dc3b78dc109ba31642c8865d03a64264222400f80062e5c0018169001e2bf41c580590ada000c0fc819b83ee2dea007c00315fa016403280030ada0eb4526838b03f20f6453a8b17165e03340388e151732003c21582e51ae21e742c88d2716b2074c0cd41f789fa3ca41e081f683373d8c5b5416982d2000c0cd806515f9066e0018afd071607b402c856d00060eb40fc8a4d086210cc0cd8b7b03ef13f43a98f471e51066e0018b2f0716000c0698a75168a2e646b88e3b18b216443d2865d036a074c3b0819b16d505a67368058828340e472740598566050401881f700b2013c00181ff051a2dac0e1816905fb000c5ac428d829201b20ffc003168905a6014816883ef0b6c0a04177800630346928ca2828301640018141197a33bc0fb8c85005a0a34001814103fe33ba0a0c0590ada000c0bb8cbf079e05045a5802d06421db43bb8d850e5e33d20bbc1f7000605da146cb6b038605a465041ff800604dc14641f780062e5c0a0ce7d0186074402c804f065e0bf41a8806d028207fc0fb89cd13fa437c6b642fd9cfa00bc02c804f000601b40a480db16d606e464a8723181901662bc80588283266c0a08a0e85db3f4417642ab83720aaa013c43509b20f2401342ed8bda10d42f28514859f355c12341eb83d6007a0b4c199006e0e5c7af87130e2a1d0c3bd905d02d10aae01b83971ebe080438a877b0a7a119a123cfc90b61016602c8b0500b20ab4155806b048e2c0a142c0110d5a06541764247855a0a140d18031071615b41d08179065e291c52682cf03a60bf40778aff050a2bcc0cc8af1048e26241dc84a913150bf61c5817905eb10c41448f291e8e3162167c3a10ada29341c5852b1b3a3be48908ec905120a5c7e780ee850b074414242ab80b22c0c1978059055a0aac1678af88557074415542ad80062bf20b1c4a90136034c3188a1f055a058a176cd7703ca122411a8d7c85133a8c0bc405980b2019c14442ad8f0e1cea144c003173901fe03f8b6a84bb0bb45cd407f8502315a02cc25d00ce0cbc14482ad00fe01940018b9b071607e40d180030ada0bb402c82e39e52433462c42d7931a14fc4c74059865e0b8c1d6856d149a000c5b58031071607e4283858b223e0874174804b00b20a6416b405980b23a8a176c19916890b8e1d6856d149a0e2c0fc8d9d0b2201940778ea3045e3a346ab805b0b610ab61448031071615b41d68003062a0cbc0e9813704d601fc1598a4d0b223be426e911f052e065c35b8ec9156e3a341568a9d008a00d40cc87088567000c5cd428980060acc170838b03f215b41d681d100ca164477c820b0a12065c144869482ef05dc5bd42b3871615b400181d305c216441c581d3041604dc2b683ad065e293477c911f052e0acc0cb86b685c32dec5cd817796b228245a2401b83da1adc0828177003602e216bc991130a0a2c4c142b185622bca168c1b9038631ba162c223045e069482842b383f2003c88d42b183862bda155c06b06fe0e84295820b0ada448428484f7052e05e421d82891b9d0a761ec8f12852f08cc6ab8d68851b173c6794289871615b473e8ef90ce204dc52685911eba10c407742858a1614aa12ec25d050a2c1458181370b9e2c2212ec00300ce09745cd8b9d0b9e04dc5d0428595ea06e457b428397be06e45b5425d96d606e45ac42518762172c0d68b04849b17445d2422987ca185c2c64203892a10fa0bac41f200d05c62b8829682cf0f141fa416387a6419209cc7e50e81024633886f881030e041d68329065601ce1ef84f121e1018e2b68e4a802315b43e7400380c60204001801101c60ec40398e7d0506000c00880e300e639f40ba407380c601cc008832f027205c4001832f00ca0244168415381c610a41c4903508c616246d18e7e82730cbc0b3806502e1018e001801101c6054c73e832f0272019404080631d35054e09c8065056504e6001801101020ec4197816302cd020600180110102038c0a98e7d076206b409c85cb170502060a98073000600440718e7d0101054e001832f040601940a94203827201cc001801101c610a41c4816703da1744001832f049a29fc2e98bf1141a2ff20a9c5d1040504e6001801101c6))) (q (q (ReplayFast.packedGroup 6 0x9200dc03100ca00e41c58527074a004401384c50ca6065c13a801a804b01fc1858986801b00340da838b0a4e10bc0088b6b02b2081c104822d045e42dc7468a95156e2b840f28035073208044e8827f139d006e03f830b19da2782008c011001e006c5a140118ada004401281f70af208fc15c801b0382003c5b48b8d15f6070c0298b1502be2d5a029c01b001e00440e0805316f228345c640538ada004401281f70af208fc27e875305760a9c02940258036003c141401b802207042bc823f071615b41d28527084a006c03c8a4d037a018a00dc025002215b40fb856d0022381c00d81c104ed006e2b68e07038217445b88bad163a2d7c15b80651669004600780111686006c09b81d30af208fc1c58527015202bc03c401b8022003c5a18579047e0e2c06081ed0152006c0c94085874a021417240c18af208fc05480b9803602e40c9401b8716149c01c801b05f902a601280118af208fc00881d3015202bc09b85d104f102be1c5856d075205e42158a4d033502a6008813703a60e2c007849f01522e2c5c68b95083617345c783091a6e3be45bc84dd0cba3d42054c011026e0e2c2938079049a004409b838b0a4e01e40d1849f03a615b405480311b3a38cc0a4826b0186132404e8637015e0e3c7ce878f0e5603040cc89f51261030615f8b34815f2eb45d98163166502a609b838b0a4e091c03cc3a50ada148c7da402187161642008c021002215e411f838b001e15b45c58afb14e22da403c83a903da05e458a8419019e423c5bc8ec91e521f8c08d813b01be2e5203cc00f0ada2e342e88b8f01522de427e87531e5219741e580788153003c0168fbd15f501f606b814280f304341c74021871607e401081ed016e10ac08e800f002215e411f81ab0ada2e2c5388b6916ae2c5413380cf00f235c462c82530cfa174c5ca407983462e3c0cc80a8804300841d68011001e15b45c58b8d14e22da45ab80790af208fc1c58065051201f405740a9930a012c4e4407d81aa03047944079962a0adc18b4021801e00441c581f9083201940578b8b16d22de406a80a8802301e40108011071607b40c9852708320e942bc823f0ada3004764824d1e520f2c0f185d1160604cc58e4011871600840f680790326078c1c581ed0a4e10642bc823f050a00442e88b03163a2ee4067811a80f30e2c29380211fce15e411f856d00f23b24171407980420e2c29381ed00720bf4215811d0af208fc2b68fd51d3e0b941ab8f3b07e60bd402480788043008403e819304ef078c0e185d10545064e1c58527074a15b40c9407d804215e411f80b902b201f205cc38b0a4e10c421983a50ada148c5268fb51ae202e462c407d8042078c1ab806d01b60a1403e82478ba609da03ec285074a294c17f81a30716149c2bc823f0ada091c2948e570cfa36040588301033201f45c042a396062eb458e815f16bd09de5c38bb904ee2eca05cc67d0172395a142cb7d05462e920f1c5d116e1008601c838b0a4e0e942bc823f00420bf40d181e30062009c2f08653032e01942628499050a09d46048e6b061618dc1578a390cc628dc52742af83322ee2142c4c5093209d41858285055e278213ac56d0fa637420f1c38b0a4e00e417e8fe7074a0bb41ab82ff1e76265c26c83c503de10d42f080491ce900861c585270af208fc2b6801b02b20c0a00dc38b0a4e10c42198fe7074a15b469885231ae2078c7788c590bb209d4025802100350c0e0328499098a10c40d1835706060bfc7ac8f3b132e279c0ad8d7f03de302473581f3008e03543b9430396622cac59a8277166500861c58527009615b42c5867d00410c064f2898913de10f412640858062021203cc079213900f601e824680230e942b68a4d0716149c215811d00221ab42d681950a5207942fc82df0cfa1be43078c58850b0a144f041939a62148c17e8193048d009e1d2802685fb0e9429185d90686194c86b42f58b22358c7f442e58716149c1d2856d0d5a176429481150cfa316430786f708ee431a006c00d1b390ace06b87a082b30e942b68a4d07160bd429340b9874a14a426d8159048d00861d28a4d08661a5472b87d30a52136c3db85b10042017c05c42ad8cba0a72155ce570a4d0a164fb86c113f10a0e2e88b8e84f3174c5dc41a18ada29341c38179034228f4031416189c205846e04277805a363c71a425f81a236ca11ec0fb07322a82114c4a901363a4a101c227060906ae0d58c73037231b20d5c1c3036e324a054c02d0151009e0138435078a408a0a1cdc10f46050a0bbc60f0c7904ae2e88adc823f174467440858ada29341c18e631d920212086c78f1b6e080a06fc3a90ada12fc1424085885608a465640538ada037c2148053023e39fa02ccc590cba097a029c38701be10a40bb858c80472e5c0698b2e801f000c2b6800f1cfa39b41c581d1005e030c02c8f73148603a40c78a2716d6082c0428a9f183e2c2c61180230946014c5e34085801e082c73e8e6d00b203a401781d11486289c185800300fe15b41c5818f1ee602145b5862d047a08ac11b85df0bd218a45528ae3021a086413b80f91386270414389c4810b003c73e8e6d00b203a401781d11486289c185800300fe2dac2b6838b031e3dcc042802302562f4a011c1f91eaa008a095cbf302160a0c07c89c0810b013c0858003010a) (ReplayFast.packedGroup 6 0x3cea0cdcd7d13d9033e06a80cf1615066686f8dcc832736641fb8431017506461d885d3000d052e0018b928237052c08d41898706141c73b8288814f029c3a5417b802a0caa0bacffd0e4e3a1202ec3470c7e13c47a183850d4e04cc08e805c816f43443268077016e397c138906082df26844fd41638e36413a055c041062600dc19087750eda1c2c055870082bf076c0ef8ca6809b00b402641578fbe384a082c1b92062409a004c665062a107c12087070ef21e740824007800e00245c185cb0012001c5bd413f81c610a41c48eef027e118a08dcaf101f22bba004c009141a046a0a2c1ff0e2d00265ce8009028901362718e871d8d00265d081ad15fa0024003811b071203a40ab802f1eea01345b581b502c62d640af8b1682c703a41c484c308523bbc7e3813f8cfe04fa0abcb4516b2076c3a3403f846208bc01f819c8013001c0048157170505667af8b6082af046c50680091739050e1e78e391b0900262e5800716f62e5c0d68afd02360c4c5ac83990836159c0dd81db0e9e00243c540fd878a0f1c05f4007828603f4003815580062e42047c0e304e23fd477582c7011e43620a1c0fd000e050c1a38f4302663cba0a4c09b166d050e00380fd020317445da40fd8b96001a052c5df0bd5001e0038b9c8047040413780a4800f001c2e28b9a800f001c1a38f4302661e5a003c11b0046001c5c4806515fa03f45ac40078a0a0e144cc8e5107962e24597831507260fbc0a18f7516d60274068800701362c5c071891682872cbc24e84c5172e106c0a1402380462e245a2806516b2110c57e40238046046a040c0d11e79008e5d08b4500460534597849d17120fbc1c98385013a026c2398b1700da02040a48e51064e259c4b2857d08a625aa0a4c42901c63bbc23286870de62dac10e82f31295020653a8a79006202043cb4023965e12740e284c5165e0274011809b127a012c48c4143949623742bd411b82362eba09ec1c716dd04ce1a38523074a38fc353412b80620d1c4e9863f1e863cec278811f861e017208dc5cb173104160ba833108890376283858c80c3038c21483871b4601b434d810500c2062205ecde9053d02be0ed8caa814b037405e409f8cae02ba03dc36d1f69010e021807a80bb18b402e400fa10e003a048c4ef1c3d02161ba81b080f70c4c541405b894a0d62012d0a700fd006611d8018801b0034736800e803308dc0f280a4801f15b400682d9001a15b405c800f0122016c08d812b004a0954342800d0ada027c00c405b8122046c09580250dce15b41d6800d223e02e200cc02f0b160d445c7813d003100962b6800d017215e40078091026604ac08d86850d0600342b6809f004a01ec0a1811f027a39f42b683ad00ca16c4042805b02dd021627b808501dd04f673e850b06a21ae40368f57027a3b4a0a1c9dd004b15b4048811b001e04ac006802f0b16142c3428683004a0eb488f8351171e204400c4025801a003c048812b02361a1473e802f0b16142c1a88b8f00da006406d8e5b13be05ec0c8802516d104ee12b81a48033006411381551cdd02e61c58fa6804b02e4012853d14620a1c5154133847e2b6208ac56d07160452095c00d03a2030208dc00f0122046c2e785d319bd047e0958ada8237047c670410d87ea1ee2048c00d1cda024203fc5c700fd0246006810d03a202442b68e72821b0034284809102ae043411b822d189e41aa086c00d0a1202440ab810d0236082c627411ba0d60242086c3a50ada08ec7f381e512b500862b6802081bf037c5f48c4501ea305a06fc14b17a203e45e240c187163be2050c42b223102460068091039e0e2c2b68591001a02440e7838b074a15b428580a10cf200bc1628a4d1eba149c1e290c7001a00bc14640a18716003404881cf1df10246006856d03a20e2c2938e7d01be036c03283a5005e15e4060850b014214240488593032e3d741e48e0b07820f1409e8f570f7220442d981e5044a18f206fc00d018214241c58e7d02ae082c0368fe7055603ba060c38b0eb2003205cca0f140a09fc505408580ee08343548084816f005480440a9815228cc510828f145902be1748d4704e502a64dc89af0516269a050c23f19ba2a745b5872315bd02461d28fe7180102160488e4d0df101fe0ca81e50b65009e1df834280370b5c2a2854113790046484897b081e2602006c011001e2e241c5856d074a149c00681c1084a009c29185d91ad2006c0d04027801a0e2c29384270ada381c01381d301da1a3c82b805304f601e6029822505ba3544166405385960b241278d50804f00445b58b45001a070c2b68e07162e09740d1838b0a4e02dc6f589c90096280a006c38b0a4e0e942b6800d0a4617646b4802703a604dc69b8079216a07ac27d80af085638841f280a10aa61ee2013c00d0716149c01382fd0072064a013c3a50ada148c6b4838b0a4e10bc21880b9003708c41178a00801b004400d800d004e2dec018828c804f00445cd8b97168a13846e087750e8a09745ac81b721f500360088b97168a2dac0e1800d162e051c5ac400d802209740d1802700360032013c01116d62e6c5cb8b4502c22dea00dc01117362e5c00d813700ca2e840b18b2e8037009c00d801114ea0562013c01105c100964e689db0522275200dc0391d1a004412e81a30036019404280ef0532)) (q (ReplayFast.packedGroup 6 0x3208cc11903d906d61ef90f08123024487741b387060a220a3c1b9028d04d62dd81351769005e7d08016816327cc05889f0833f35c487741558b762e9a0a6c5bb170504d67548b9082330df4006411787420032040c0e304ae04d404040a7810e02b404780a700b6044c04e81190b3205540f481df01c6026c48685bb029a03c408b8ff50d36250c00a82a5213d05360ef8eb9029a1c5c5b0873d206a074c24881b312690556089809d026a10a40718389032216ec5b9815501f62dbc1cf84b702a605e20aacb53029b038c748814d036a098c7b980151dd5046604d80e30b32077c0aa81e9121a067c07d8119169212dc4a3419f83be2cf475c87170e7a067c024893503762d3481a8491036707f4096419f84d616ec5a6415582262cfc17980d1122224347e282df0405025e04b83f6814f029c0aa8113013a077c0768599013606742dd8b1f03a607a458781b71269067608980f5018a2424087890c82ab0e6c5a08b0d03be03a2053c19d073616640538b671622055407440a781360a1c58983d7014e2c3a0cec09b167e0a1c586414d873615a40f081510366015a09ac389043a186430f8ff8811f044c018805b00ea0d2c0ce8f7303aa023c315822b0476189c0cf855e811f038c833834b1e860f7401890c909e20534702858504e205fc7f984b7026a086c047419d86963d0c1e58075042e06742dd8b1e842f053403a8113013a0d2c7a182170b3207a404d8b3f03be03b413c85bb181509e6062890c842f16640f4827d043a07546ce845b0136077c4a48935053625020c8c09b010105be13e811301ea031c0c88fef02dd067604d802901ea3a148508eb8815b067413c85bd015a038c73e8216815b3dd45b88b1d01ea3ae4389872b0e9202b45af428785e603d40638df11d7106760ce82798b7a2c0a0cec11300da16f45a5821716be0e242b481b7052a3a445c780fb01ea2eb40ce8b1c842f16ec5da419d896e054c0ce414581f6051484241a18136068200bc033002e0d147a583f1204a37e20f1c39d068a37e401980171e9613e41df83f7047214bc524416b89823dba0a7c4b7220d03a607a81652142015a053c0d10422029c0b54087810e2cc4043806b0419021e0f180e9029e021a107c4b7067e085c883414f840e0d241ce902f0b822cea043caf1010e081c7cb814e83070cfc883861713ae066a043c087029f2cb413c8b32810f081c1a58b2b076e0ee41c48599084605e4043833f08c6185c0cb89d707ce066c2f986830aed021e21180c3008e03b4071804b161601c459683d700560c4c02080370fbe1c743b68087064a2ca4107821109ba257c5928183029e1c4a142cb2d1c6e2cca141c5bb04a103a60f1806b01d109fe2dd825281d309cc13780e90b76094c77185c10411066e0cd848684f340e44af400380060b4212ec00304b909de0018dea84eb000c5394273800629d2137c00314f1095e0018b6a84ab000c62a425380062e72128c00318a5093e0018b98849b000c5bd424780063302122c003198509060018b9e847f000c610423780062c5a118c003173508960018b588433000c5c4420d80062e5a104c0031741081e0018b2e8403000c53b41ff80062d120fcc00317e907ae0018afc83c7078c2de8b34803b0e740188017068a3d2c00e83dd012e3e5c1fb41e380d606c600185bd173506761d1842302f1047e85c801700623d2c2f1811e83370bbc24241918e1a26fa0c0c0d5052505fe1c4842901c6118a0acc5c9000d04162458489085604120aacaf703be2dd20a5cf4f0685000e2e58002820b10b40cd405b822601b2009c6a71d4a004a001c05b02aa000c1d8800d00b6170c5c94101885e05e202dc1050b862eec02d8b83047e01740804105820a0ec40068fdd029504161d8800d0209052e2e185d1176d041602d82b480c3146468b852f030205fc113861f039e086202dc5cb00c2016c08040eb8a460e947108a4907ed01862e5805b01d62cdc802806081d7016c0c881050006016c5c885c3177603ac1618da70a05041602d819100b6170c5dd8a87038a03ae2e5805b174e018402d83911f7a3ebc000878d0e220562030c25100b70ec4006805b0b86052a02dc061076203ac02d806c81d7170c1d8800d005601845838fbd1751016e2e183b1001a016c0758a0d1761016e2e183b1001a018402d8105164210a4071806d14fe0bda082c5c3076200345ba8061160e032c5b181db0209016e2e183b1001a2dd45d4802b01ae016a030c0610af208fc18f819d076200342e18b6300c209f41c581b105822d3c59080e1036e019459c81d3063e2ea481980d3145d06c62e183b1001a078a030c3a7076200342e1838b03d6019459c81f900c210a407181d102f203642c48ff9013a06c20fcc5c3076200340328b3916ea2ea406a802b00b507ae1d8800d0b862c840f1c06513c62ce20cecf7501da074c34781f70b1e346c2b7861b0a2a00e41d38fe7037a0efc0ce411b82362ccc58d80f51601033e0678b6d1662031c58c40cf819e0914594405b80b62ea20e2c38901d236446e584bb08460ea46d5821702da0e240c78573074a03a46e584bb1b22090c10b83f10119004e1c087b30d4e0d1c009862d06522a6409941b196ea2d3c06882110966026c4a68455121d06ae2d28342834b08741ef831c8343084449b419d8aca) (ReplayFast.packedGroup 6 0x11c7b68b55009e0dec0c780950376076c075808c812b12dc21183a10b4e36247b5408d896e108c1bd83a1067e023c0b68487090a1fac35881a9061a251c48681231285011e04d90d301060274009803716aa0e8421184b71b560dec0c7809d009e06ec0ed808d1426023c07585a71f2e3dac02383530fd602541758337031903ae0258934811f0dec19f8c07029d02360468f1c806f0dec0c785730742108c25b8dab013a020c02780e320ce023c09a8eef02fe090c7b6816d0c2e19bc28b8d971a9a12d45c3401386f60e8402780eb0062006409e8013069600fc01b83ba827b013c085809b02c604f42e2908282c7013c085809b2176013c085809b02c508f62e28c2a82c7013c58d8a59006e03f200cc37b074210a48338179006e15cc7778019036903ae04d804f01d6042c06f813d12120314589413d81da012c0b1813d123d03ae02780e3047a03ac5aa825901a22de45b384431eea2d0212cc09b16fe41e45bc423d8b8a2e02115c4b708460fe47b54083863e013c04e8083034e01b41eb809b005625541dc8961093a12d4254822b06920c843b6877717462eac8468b8a845725842548ba7043717145d2408393c6086c58f821b0106434c1c4823d096e3db4115423d81c6013c075822b84563e4a11dcb6117220a545a6422b8eda1c445b08e451721086e04189e321a60e2404e83d70056026c19087750eda1c2c10d822b096e3f947b68b148457013c58d810b01f603f410ec3b91249086e38883a107120c7c071842902f2158c10d84b71fca04d47b68b57168606ec837421b809e03ac10d8b5d1d822d5a10dc1bb03b6391475a8d411719020e4f1821d163e0874869809d07ae026c18f804f011e086c3ab808301a22dcc7ba8bb503463ac4496893307721384498849d1915020e1eb802b01062eba10ec9e3043a171458e421d87ae00ac190876d0e220c7c027808f0b8a2eb411e8b5e843725541dc8eee842f0bcc6f241df85f6197c3cf41ab9fde1fac31e9014811f0e240c780e3035601b425b808e8357038c04e83a908460e2403684b7067e053c4b486870c2e18dc4eb8957090a06ac1a9416381f603f426082810616248a07ec49d01f624a201bc3a1077200dc7a140eb87420d240758e21007603f4829819282ab0e240768f751d3a11920a2c6ad097a05120a6c0312172443c7a541499d163b0a074c491097a03a20a2c26d211a0dd43bf8163091503a601980550772353449e850d0b021a444b8405586f2391c19489391b8a16044ae40439e523d0c1a58732806f006422840178bc63a9a005c04f002e021c074838b086e005c005839b0b32013c0ef83d300aa07440f48b270ad200dc0d38b2b13fe06e459484d700862c2a02ac00b002e0f4c5928029006e2cac5938e2b152d00de005801703be081c07484370b3200dc03a805481d3002c00b85bb166d029e70c874e80ab2cb402a8b34802f002c2cc804f028a05240ef81e9002e02b405384ff1cfa07447ba858f1fd6116422d82810616027450c8a17081a250a00bc14d03be052400b839b01d22c620a6c1df002e0c7c0058599009e05340d381e901360f5c04e8944829b05240278145014e038c73e414983be005c18f8437034e0f3c2548599009e086c0f48a1d0772286a0a2c00b0b76053421b804f014e3dd45b98017063e094c0a4828701a22c7c0a28135175d05362dd8ba7095216ec00b83d7063e069c0058253029202744b080010b822ebc25e8bbc826b12dc7ba838901c6023e09f8202802f013c00b814d0136023c21b80a71cfa3dd40718b67050e2c4a047c00b002e023c09a8b7d042e12f42e08b86829b005c0a64135802e047e5be800116fd023e12680178436005c0188f9f0b32013c04780ad174a00dc11d408f801602740188f9f0b32013c21b84a903be026c01b8001043a16f42e08bb903d212f44a3400187a6034c04d8e270002020a01bc0311f3e42e408f8f4b0a0e430200bc21b0b32013c01b808f015a005c115408f843600dc2cc8437026a005e01890b9023e005c7a585f51c3500de10d804f1f42023c0aa821b06963d0c01890c90c36013c7d0808f07ca0f041df83cb070a12a404d80d304b216ec5c8803712be16d438b8baf0e7a0f8c50f8bbc84b3077c1cd8599073a0d0419d9081067a289428d8563006a34d438987190e2e36dc3e4873d088e16ec2d1812f143e197434e82f10df22ef2041c09b010508ee7548b8a84572e2c7548ba4843b2eb47548b8c82030e7c080421b809e002c03642178952069c04e809b20ed083e21884331eba3bc20f1c9130772246203bc379073e16dc74a40179f42005c0f1400b80d601dc107800b049e077c10b8e7d01b6258c11b421780ee002c127841b041e0e6c0ff821b049a0c4c10b421b83fe08942de856904620a547ee821880ef044c0278086801701ac107804f0226021c1cd80770626002c12b80e703a618cc6d181ff1f6e08dc20f821784b20892005c077009e044c04381df079e0c7c21b8599034e035c005823701b63aea005c39b0016089203bc20f00ee039c0e98d9d049901de0ef820f009e095c0898087086e16641e980d7042e08dc081842f01b602ec73e81e900ee07fc4d1821107ca187c4cf421784ae01c47bb8224841f01ac13f4009806e0022101c39f041d01ee1ba807a83db371c00641e186d2)))) (q (q (ReplayFast.packedGroup 6 0x27404d805701c60e2c1ce908902a6130405883490076013c0f4800b1762039408f80fb21b22482058c00b177e173c5db40578016090201bc4a920064002000c013009e15b4006837d074229340bc8431085200040188017195a3d2c01f8188802f3d1c06e83e48003005c009856d001a0df41d08179085210645268119034e00dc06a809d0002015c564809b07a62454025820f1276070c63e405789520aca01bc0131746127407d80370e6e097a01bc3990e221e1402b847503ae1a740f64017802604640588037006209ac00b403781620274009856d001a0df41d08179085204640d3809b01a600041e980368163004c2b6800d06fa0e840bc842902322e8c058803104d62db2058c09d002615b4006837d074205e421484310866293408c804f093a2db40e9869909ae04dc05f8021033e068c60484c7001e13744fa80b0817f15b4006837d074205e421484310866293408c81d30d32135c09b819f034630242638930813300ac765401780022dba009c01300162eec04c8013002e002c0498ba8811f013c0f482f316422d8c0ed816e802f004c00b808f01fa0bcc04d800b17762c8407a80c7024e1ce45578b62811f434c1bf8017002610a407180bf029e080c04d809d01fa0bcc04780d11221023e19f84b7073e07cc37384851f2e023c1a28d7c81fb002c5ba40bf802e434c027809b013a026417980d101c6244418581f31be613040c9817f1232245c7c58405123502660058013002e2dd200ec00b1751005e00e801721a6004c005809b015e02fc04c8ba909520f4c1148c3303be30d41f181108133002c009801d002e026c04e80af009e069c04c8043009624ec0f88945021e249c07a8b20817f002c00980af0136013c08580e9017e0274484804b123e07f40f88f61164102be06980c5184d010e0d380991229005e00e90d3002602bc1bf80e109ae040400b809b013a010c0058099009e07a448a894501a6057a057c01d0026038404d809d009e07a40058ba901a60004057890c817f12742548d0281330f4c1eb8cca803b434c076837b0026013c05f80fd073e108c25b814f067e0424343868d0cf6066c1df89d7013200c400e90b9008e381207ec0bf21a603b404e800b0026026c7ba804f021603a44848123124603f462d891d024217240fa819d186503f600584c101fa2ec2091c2fb024624a42608121818a30d205fd0d3013a002c009809b01762efc17d84b5024212dc4a98d83017d048686980bb01da013c0908d8321b23fd434d82a5002a290a090c01321a6026c05d809d023f013c0f4800b01ca250c17d8bbe81cb002c0ed8b628133108c25b839f033608ac7328d7c80a302640928050817f02ec072842920d20dec1cf84b70202053c19f8dab03361a3415483bf1afa023c10f80bf068a134c0bd41118b8a30ba074c0f501f630b205dc37b02d5024e06a84a901360f4c10b404d879e0132046c3a1061607cc7f786ad097a1d7c244848b078a0cd470840839b6e1994169858280ab013411240519252271c090897e806b00c41d08423096e36ac04640138136004c049805121a60dfc02a84a901a60f4c7498083013a047c2f18095006a02ec31f861b07ca16dc2b18bbd05f61e7c3318b7301d23e8411d40e99c36135c58f40bb86962ef42e78bb4806b0dfc1d483452172186c1f285f707820efc2db805d067634540a685a5006a123c07890bd017502561f184bd1232012c49e81f103f607f44a3893112a6062c09d408380aa12a404d8e9307a6034c02880130106069c60d809d1936245402580e1057a24ea02ac05100262e9a028c0930026026c869809506f2047404e80510952034c1e98e93042e044408f81df01d20d2c018891300960152074cb7701d2246407085c5186103a62f180e907724432074cb77039a03a208fcf4307722582088c4bd0ebe24644b0804b21663532028c0510222047c7d085c91952339c2218c88823f17142e48d0882230f8c10d405180620de41d4809b068a42e47a5875f0c360f2c1f285f707820efc2db805d067634540a68d490b4a00d44ab848f092203c405d87390e6e01446db871101a633ea05dc129025a030c790828080a31cdc388805103b62d6a04ac0130136020c0d3809d16fa12a406983d3122a012c49d81fd0b021e7a049c01301262ebc0008ba68127004c04d8083009e027408f803100da025405d803f174612a406983d31d26085c5b78b1b070a00c426b80e1122a246405285e3077218fc30d809307c902ee1d083850062026c1a290b91e96186c1e585e3026614441dd84910176034c749821716de135c11e40bb8b8a33fa04ac04f0136004c0368083023e00c40008095007e04d4061813d1f420d2c86484f11e86186c05283e50126031458c40938786395c33780bb05ce044411c815b012504f676085c519c504d607d849d02922e2a04ac001070a00c404d834521723d2c30d85e302660f9428883bf1a2a00d474780c301a23da45b64037922a03845b740138106013c86983a1002600dc21184b71b5602545c14037809e2e0c00c809b175e2c7c24e90628027434c1d0809d0106013c0098423096e36ac01b80958062023600c804715322a6c6ea8f29069618541bd818f0ae6047425b842302aa1f640d58692808f00fc1a28f96806f434c1bd8083013a004c25b809b006e) (q (ReplayFast.packedGroup 6 0x2cd470b876d0eee172459d875f097a0d248468b2c806b0f3c000856706262ccc0ed808b0732106c22b80a68057004c0008b30803b434c1bf83a10026000400c856d02f21064598801b164e2824592401b8ada074473e80b90182030c26e82ac8033000400e40138016000459c8013038200040278019006a081a00cc01308460ea41c4800121a612dc00c8f6d16562cb401583d702ad00660e08b370b8a2cd2009c0130062000400c90d307420d2c8648a5d14be01cc7a140198026000402790d314ba297c599809d00322c2c00d81411659006e1d08031068a42e47a590371a920f740da845112ae135404b401380260e24000801b0ada00341d08a5d14be2cd40bc8a3d00c63954290807a803700040098b2b21a60e840008b37003640bc2e48b3a8037000459a83490509004e29a80010026006c5998b2b06a62cb481b8d8516761df4318878907ae104a00dc01d0ada448c01281f7161639f400d401d8b8a2cda00dcb3316562c945938b2909c2028c06581388027000400685c504a1003e21481788003000400780130036002c1148ba88037002c590401380160004007801301da2dd45b181b9011d004e00780010026002c027801b00623684021803b013a026c036801d0952078a021c0d1182100ee009801b0062003c000800b009e027404d806d0076011c1cf8423096e04240428e628077013c08580e91211006e00780010016027400d80af0075006e005800f00260004021809b013a013c008801b021603a44848121096a08744944043801609144f1823e8077026c021401b873e0df42118011096e060a008c37d0d06130423180571dc1003e0008013009e15b4006837d074205e4008803100ea006c007802501de01a40e981371e523d2c08080c0803700c42b6800d06fa0e840bc8a4d084601a47948f4b148e3b22007c031013a003403a82db0ada0df41d08179003601ec0078e9f03de00ec03484c70f7100ee0068075001e00c42b6837d074205e421380fd18b200ec1a28f4b0892078200dcd9d013a15b4006837d074205e400d80690092162c7944049801a00c47a58da100ea0e842b68c590a0e012431e8227059d01a61e08016809300c47a18f4b07721bfc3dc81f307f5006e00680630d06130481b832708c10046009856d001a0df41d08179149a00040278011084616dc0d3801b01de074c09b80210182185404e80490122088c116822f0c7601a40f281ec8093030400680210ada0df41d08179149a003c03485ad00fa00bc16280a08037004c2b6800d06fa0e840bc80110846069c2db811d149a0004027809d00360144024807f1a5e1834111869503a6067a03fc00d1cfa15b41be85b7023a0e840bc8423009e01a40f681950b5a044429181e5046a41ec6da90bf0ac10126006804900a300341be856d026e3bfc25e86ad011202342a686fc8037003404e8e7d0ada0df41d081790846069c08e801b001e014403485ad00fa00840e9807f05021da44a5407d8c2a134428a406988f201a2028c00d009339f404e856d06fa030462c81d31ce20234140894a803700341d0837d0ada04dc77f84bd0d5a02341a985ad021e1bf4294867d0c7a088c08a4011802615b4006837d074205e4000801b0022009407781d3026e0084263807b0a920782012c56d001a0df41d0809f02f10046009800d0742006c04e856d06fa05e40278025034e0044263807b01ca07842a681670f7100460278013003600341d0809d004a069c000810b0ada0df40bc8419026e012400884ed086a0f14028890912fa100c4bd40518002013c04c4011809e004c00d800d074202740128137009215b41be81790832043400881e10dd2350a024c001019d004626e804f0026006c00683a1013a00940d38001021615b41be81790832043400881e101ea03ec06f8491184a01f45b740258ada00341be83a102f21094058807b01ca0fd40128205089a05a40f040258ada030462c804901d5006e009856d001a0df41d08179000200940d3801b01de074c09b80210182131c007807b0202027405f401b804a069c02780010216004c2b6800d06fa0e840bc8e7d05da02740d1802118b2074c0cb84351ad6033c00d86ef1f160142012c0130ada00341be83a102f2009404fc44f00960302012c013013a15b400683a1000202c40078025040a03741a981e0804b15b40fb80b1001a0a0402783a106fa05e421380251cfa068c03d8e9f001e027c0608c5909a21454738861b08c20ee402481ef0a2602a4735406989021ee2028c069121201444bc41118ada00341d08a4d1ac6162c6b8807f2081043e00683a10ada16b41be858d0df61bdc2a4825b02ed006e008801b2105043602780010216069c2a98011013303d407d80df01323092080d11f052e3bda07ec00d074215b4781820501ba1094226810c81d715b400683a1149a0df40bc803f147903961a4826081bb00341d0837d0ada05e4102807b089a02fe81e81e0807700ec88f40b1801a0df403186830982015e231846112b20f041f3403b8d6e01ec1198d568003004c02b803104d60004005803b013a026c02781e917522dd45b180d30372076c075890c80af0004005809d013600ec0d3804f03d22e145b1903303b6251201dc00100260e2c02b803b020212dc0a9403b800200ec0058bb11d822e4a01dc0010026) (ReplayFast.packedGroup 6 0x6c016831f0096000c70680110079006e001801b00ea01a200dc5bd00ad00560e8807e80071664001805b010d001e0da83810ae6003a002c0050036095c00a82090d0e001a00ac0150b92094a003c005008e00540d6824d0036095c076838104123a0c00340158036095c00a800d048217040208208802b005400d825706de07dc0024015801a0904002801b04ae1a3c02381131eea03b469681d303fe014c03c8015004e031411b869b013a089402f81b703ba026c49a4027800a34b400a8f7503fe074c076800d0482011c11281b703ba009c4c9805f0d35009e006824104de09cc00285bd04f608c42f781bc8037011c00d824d035a00341208005010207fc01385c1041207447f54027801a090427f81b08037011c04081ff04de09cc0028027001a0eb4879801b04a5009e002808103fe09bc23d802681030014040827d02ba07540898047035a093412981c9013a06940d040818146057413e81130136027404040a3801a090411b80c703860bcc11282110165000e21b80028003000415840a180022c1204fc001160d02660008aee812f00045e0409180022f8a047c00115f502360008afe8117000457b40898002295a042c00117ad020e0008bd880ff0004579407d80022bc203dc00103f101ce0008be080df00045e7406d80022f52034c00115f1018e0008bcc80c30004580405d80022bd202bc001160501560008bca80a30004584404f80022f6a024c00114a9011e00081ea808705744ca80d90f5a39c47ec4035817a38f2001c001000500a68498e96800b000402381eb000a06b41264005800200140218252800b15e40ac8001000600040f5820d001a094c1e9800504120194103809b01a60022002c385001a094c1068035000207ac0328207013a12a404d80d3000a03c408381291ece08da002c00d04a61ab435d8599044a024c12b84a907a611a40028175009208dc037824a800b034c1008275000a00a40ff81cd09ae247c49f823701ee03cc3518ffd0fde1e943d3870b0e7e3adc09781d905f20882024c00109520f4c0f583ab02ea061c11b872509ae10bc38581bf03fd011e0008043801a000a020c68503a6163a01ec00115fe019c106402384ce008a01dc0ad010d00e60db89928067069c4ff4023854206ba001c1eb041a0194120827f00660e0c10384a90006027404d803b075605c40e980311b3a030c01e82250082142c72e8e4906aa0f2c05285e30072008c03080f1068604a41f684150e75010612e81a3125606dc0ff403d8066000c04e8207013612a401d81d307060eac0b884fd02563d1479484cd014a24f401e81ff0426011c1d58eaf00be3c5c082403b8006081c25480330136027426281d30062010401d850b1cba39241b18355014a0c3c2f18039004601840a5404183a6026c26284a9013a24f46ce80e1063e15e413e853509fa04ac7a2896d1e520c3c72886b312ca25cc020815d09d61ed43de875b0fd21d440e58043008f07c44a340439f0e017c098894f1252254c16a8dbf04d211c417d86a4808307fc01ec1b7044900ee12e81a3126100ce103800307a6069c254809d0136258401984cd0d0a05cc01d81d3127500ee0fe81fb03e2254449790d5128900de06981650e4e3b12019c35712a9000e00181ad0066095c01b809b04a60bcc06a84a9038e020c6ff40379eca091a001c207000612a412b82f30136035401b824d0076074472e8e4906aa0f2c7a6865d0f3d00ee254825701aa0bcc09787390e3e06040ff4003874e00e4103825701aa026c04e82f3095204bc39d878700760934018812b0006142c72483cb0bc601846ee400384ae000c12e81a31256012c485403b8952026c12b80d505e604bc39c8db7063e0f5c70e8ec5034e093c11b896112a2079c12483b280670a0c12a402784a616ec12040238066392428581cf00720e9c4ba8d0503323c24013821480173d7405c4009895e077a000c00100160024120400180d60002004c001003a002200fc00d07420df42b684fd223e0a5c00f401d80d60032004c00100d6094c000806b02b20074004827300450026000803b044a159c12b826f04e602d4106804101ae17142e48231041236bc3408219046e0e5c004403b800209cc199802383fe0894221821900ba006a00ec01d03fe09341eb8054803b00040ac802304e6007410682570cca09341e781a701ae00ec11b841f088a1e7469382770f8d00ee06d86810d2e26ea011c00102b209cc00e800101ce3da41b381cd049a08341e7827304de069c00d84f3004608dc066899d006b06ec1124023820603fc011817d016d00767ba81c480371714118401986f23c8a009ce011e950006000800b16720004869801b0032004c03a8b348027000459380010032006c8698013003a2cb472287150b9e1dec59d8d85006a2cca00ec56d0742398c018837900d23d2a00cc01d0036434c0008019164e2cdc59a8b2d1f42110c59240358742051200ed0d30036004c00e802ba1720d147a1861b029a0f942fb805c803b434c00d801900023e8459a401b80360004595401b80022c9c000801d006a434c1bf83a10ada05e420c802b00360f3c0278b35164a06dc016815103b600ec59681431666046458580510156126c59d403b8742148c01e87e0806b0004593803500022cda01ac02b003a434c000803506fe))) (q (q (ReplayFast.packedGroup 4 0x5408b856d001a003c046807f002201a40e1821105e6005408b838b0ada05e4006843108660614526816100ae01240308d7100b100360098015071615b40008003001a063c03580ef1cfa022c00d806d1616018c0a3805480370e2c00a80130002000c006806b0ada063c0778e7d00fe0344108809900ba023403882f30386099c01a400d80260044089801f001a39f4738801b0226042c04580d10422046c4bb400d8022044c00f8013002a15b401080b9001a027400d81910115007e0098015004a03ba00dc085012e013c1328082802300040088002802700540e9802109ba030433c865d0ada07dc09b8001000601ac08b838b02f21064526807d011a0124069829d00d200c403b81b30026007a00ac001013d00362b681d303a21eb47388c588017045c2b68a4d0416002a001c00d00f500060018001002301ac03e4001802a0044045801b000200f41ec831f0b3207a402e81dd037200ca000c027002a004404582f301a200040178f4d1ee6017432e80990ad207740dc802280030054008808b05e6034403f80010422010c071809901660172008c01b063e000c035807d005a00f407680110b820142016c003003600541bf859901a600dc04c805d09ae03840ee807f03d200e2013c4370075005602e8015152e1704028874b0ee2) (ReplayFast.packedGroup 3 0x11c03580050126022a003c003008e01ac0448049002200541dc8013000e026400280010142171402b801913c6002a003c3a101763bbc003813e8027000c000801301410056001804700220004050903700271724028400380ce01940014011802216ec04f401180020282007c3931d41003607c8028801709340338068800b081c033807c800700141034001871600542b68117002600340c2800f00020074005806f16de024475980728003005408b838b0ada05e40068431001e005c0188015022e0e2c2b68179001a10c42198a4d0002000c7948f4b007e13d2005c015022e0e2c2b68179001a10c4219800b0716)) (q (ReplayFast.packedGroup 2 0x14003808d0952003c04c80c9013a026c01b83d3001a00240058061012a0142007c003008e001c046806b000a034c0018001000e0234009805d0142011c1bf84d700fe01340058567008a038403580050952004404e809b00560f4c48c87f5011e00241dc80510ebe003c03040138006001c04680010142) (ReplayFast.packedGroup 0 0x60004050804700d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24597 : (runProg 6 (evenMask 217) (s24597,get4 s24597 0) p24597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h24 h36 h38 h44 h56 h68 h70 h72 h74 h85 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s24597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4076,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5431,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2226 44),Z7171,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u10 Z478 10),Z4388,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1502,(R (R Z6012 u4 4) u68 68),Z1502,Z1502⟩,⟨Z2420,Z7529,Z2420,Z2420⟩,Z3197⟩,⟨⟨Z753,Z4708,Z753,Z753⟩,⟨Z1645,(R (R Z6743 u4 4) u68 68),Z1645,Z1645⟩,⟨Z2581,Z7834,Z2581,Z2581⟩,Z3317⟩,⟨⟨Z933,Z5070,Z933,Z933⟩,⟨(R u101 Z1936 101),(R (R Z6844 u4 4) u68 68),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u56 Z2768 56),Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4152 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1377 27),(R Z5588 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),Z7375,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z4468,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨Z1524,Z6282,Z1524,Z1524⟩,⟨Z2444,(R Z7606 u85 85),Z2444,Z2444⟩,Z3232⟩,⟨⟨Z789,Z4923,Z789,Z789⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6777 u4 4) u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2621,Z3415⟩,⟨⟨(R Z1037 u88 88),Z5104,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1987 101),(R (R Z6862 u4 4) u68 68),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2824,Z3745⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4248,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1395 27),(R Z5776 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),Z7444,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3105⟩,⟨⟨(R Z670 u69 69),(R Z4560 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1545,Z6522,Z1545,Z1545⟩,⟨Z2475,Z7745,Z2475,Z2475⟩,Z3268⟩,⟨⟨(R u72 Z817 72),Z4966,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1815,(R (R Z6796 u4 4) u68 68),Z1815,Z1815⟩,(R u56 Z2660 56),Z3488⟩,⟨⟨Z1104,Z5211,Z1104,Z1104⟩,⟨(R u121 Z2096 121),Z7054,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u56 (R u24 Z2868 24) 56),Z3786⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4316,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1430 91),(R (R Z5974 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,Z7482,Z2378,Z2378⟩,Z3173⟩,⟨⟨(R u70 Z705 70),Z4628,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u91 Z1585 91),Z6610,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2557,Z7775,Z2557,Z2557⟩,(R u56 Z3284 56)⟩,⟨⟨Z896,Z5022,Z896,Z896⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6815 u4 4) u68 68) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2699 u120 120),Z3603⟩,⟨⟨Z1164,Z5366,Z1164,Z1164⟩,⟨(R Z2164 u108 108),Z7118,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2931 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4092,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5443,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),Z7310,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z485 10),Z4416,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1506,(R (R Z6020 u4 4) u68 68),Z1506,Z1506⟩,⟨Z2431,Z7556,Z2431,Z2431⟩,Z3201⟩,⟨⟨Z771,Z4904,Z771,Z771⟩,⟨Z1655,(R (R Z6747 u4 4) u68 68),Z1655,Z1655⟩,⟨Z2585,Z7839,Z2585,Z2585⟩,Z3325⟩,⟨⟨(R u27 Z954 27),(R Z5078 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R (R Z6848 u4 4) u68 68),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,Z2788,Z3668⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4168,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z1381 91),Z5607,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z7387,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z621,Z4496,Z621,Z621⟩,⟨Z1530,Z6362,Z1530,Z1530⟩,⟨(R u44 Z2448 44),(R Z7622 u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3239⟩,⟨⟨(R Z799 u8 8),Z4930,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1760,(R (R Z6782 u4 4) u68 68),Z1760,Z1760⟩,Z2632,Z3441⟩,⟨⟨Z1044,Z5119,Z1044,Z1044⟩,⟨(R u101 Z1998 101),(R (R Z6872 u4 4) u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2850,Z3750⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),Z4264,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R u27 Z1401 27),Z5799,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2356,Z7450,Z2356,Z2356⟩,(R u121 Z3132 121)⟩,⟨⟨Z675,(R Z4580 u36 36),Z675,Z675⟩,⟨Z1550,Z6550,Z1550,Z1550⟩,⟨Z2485,Z7756,Z2485,Z2485⟩,(R u56 Z3272 56)⟩,⟨⟨(R u72 Z821 72),Z4977,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1850,(R (R Z6801 u4 4) u68 68),Z1850,Z1850⟩,Z2676,Z3519⟩,⟨⟨Z1113,Z5315,Z1113,Z1113⟩,⟨(R u121 Z2109 121),Z7064,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u56 (R u24 Z2874 24) 56),Z3824⟩⟩,⟨⟨⟨(R u72 Z388 72),(R Z4332 u36 36),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1467,(R (R Z5986 u4 4) u68 68),Z1467,Z1467⟩,⟨Z2382,(R Z7490 u85 85),Z2382,Z2382⟩,Z3180⟩,⟨⟨(R u70 Z712 70),Z4648,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1592 91),Z6662,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2563,Z7793,Z2563,Z2563⟩,Z3296⟩,⟨⟨Z906,Z5033,Z906,Z906⟩,⟨(R u101 Z1892 101),(R (R Z6830 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u37 Z2716 37),Z3619⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R Z5376 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2168 u74 74),Z7132,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2935 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4112,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u10 Z1324 10),Z5457,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2242 44),Z7351,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z554 91),(R Z4432 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1511,(R (R Z6028 u4 4) u68 68),Z1511,Z1511⟩,⟨Z2435,(R Z7578 u85 85),Z2435,Z2435⟩,Z3205⟩,⟨⟨Z775,Z4910,Z775,Z775⟩,⟨Z1659,(R (R Z6768 u4 4) u68 68),Z1659,Z1659⟩,⟨Z2589,Z7851,Z2589,Z2589⟩,Z3382⟩,⟨⟨(R u91 Z977 91),Z5086,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1962 37),(R (R Z6853 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2802 u120 120),Z3691⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4192,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z1385 91),(R Z5667 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z7394,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u44 Z3069 44)⟩,⟨⟨Z642,Z4524,Z642,Z642⟩,⟨Z1537,Z6400,Z1537,Z1537⟩,⟨(R u44 Z2452 44),Z7694,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3257⟩,⟨⟨(R u72 Z805 72),Z4945,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R Z1787 u36 36),(R (R Z6787 u4 4) u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2644,Z3447⟩,⟨⟨Z1067,Z5139,Z1067,Z1067⟩,⟨Z2011,(R (R Z6876 u4 4) u68 68),Z2011,Z2011⟩,(R Z2855 u120 120),Z3757⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4280,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1422 91),Z5851,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2366,Z7464,Z2366,Z2366⟩,(R u121 Z3142 121)⟩,⟨⟨(R u10 Z683 10),Z4596,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1559 27),Z6558,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z7761,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3276⟩,⟨⟨(R u1 Z836 1),Z5003,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1867 u68 68),(R (R Z6805 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2683,Z3534⟩,⟨⟨(R u70 Z1140 70),Z5328,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u44 Z2129 44),Z7072,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u56 (R u24 Z2878 24) 56),Z3837⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z4352,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1483,(R (R Z5996 u4 4) u68 68),Z1483,Z1483⟩,⟨Z2401,Z7512,Z2401,Z2401⟩,Z3186⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨Z1606,(R (R Z6733 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2570,Z7805,Z2570,Z2570⟩,Z3303⟩,⟨⟨Z920,Z5040,Z920,Z920⟩,⟨(R u101 Z1898 101),(R (R Z6835 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u101 Z2734 101),Z3635⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z5383,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2207,Z7136,Z2207,Z2207⟩,(R u121 Z2941 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1356 u74 74),Z5535,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2276,Z7358,Z2276,Z2276⟩,(R u121 Z2979 121)⟩,⟨⟨Z565,Z4448,Z565,Z565⟩,⟨Z1516,Z6158,Z1516,Z1516⟩,⟨(R u44 Z2440 44),(R Z7593 u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3209⟩,⟨⟨Z781,Z4914,Z781,Z781⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6773 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2593,Z3388⟩,⟨⟨(R u24 Z1002 24),Z5091,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1973 37),(R (R Z6858 u4 4) u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2806,Z3727⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4216 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1390 91),Z5737,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,Z7410,Z2341,Z2341⟩,Z3100⟩,⟨⟨(R Z665 u69 69),Z4544,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1541,(R Z6438 u85 85),Z1541,Z1541⟩,⟨Z2464,Z7738,Z2464,Z2464⟩,Z3262⟩,⟨⟨(R u72 Z811 72),(R Z4956 u36 36),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1811,(R (R Z6791 u4 4) u68 68),Z1811,Z1811⟩,Z2651,Z3470⟩,⟨⟨(R u24 Z1097 24),(R Z5155 u36 36),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u72 Z2055 72),(R (R Z6880 u4 4) u68 68),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u56 Z2861 56),Z3778⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4296,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1426 91),(R (R Z5966 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,Z7474,Z2371,Z2371⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z695 u6 6),Z4616,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u27 Z1571 27),Z6570,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2532 121),Z7766,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3280⟩,⟨⟨(R u65 Z872 65),(R Z5014 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1879 37),(R (R (R Z6810 u4 4) u68 68) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2693,Z3575⟩,⟨⟨(R u24 Z1149 24),(R Z5353 u36 36),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u10 Z2135 10),Z7084,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u57 Z2916 57),Z3861⟩⟩,⟨⟨⟨(R Z455 u74 74),Z4372,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1498 u85 85),(R (R Z6000 u4 4) u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2411,Z7523,Z2411,Z2411⟩,Z3193⟩,⟨⟨Z728,Z4688,Z728,Z728⟩,⟨(R u24 Z1623 24),(R (R Z6738 u4 4) u68 68),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2577,Z7810,Z2577,Z2577⟩,(R Z3312 u120 120)⟩,⟨⟨Z927,Z5062,Z927,Z927⟩,⟨(R u101 Z1932 101),(R (R Z6839 u4 4) u68 68),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2753,Z3644⟩,⟨⟨(R u24 Z1212 24),Z5402,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2220 u108 108),Z7160,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2945 121),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4080,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5432,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2227 44),Z7297,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z481 10),Z4396,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1503,(R (R Z6014 u4 4) u68 68),Z1503,Z1503⟩,⟨Z2427,Z7530,Z2427,Z2427⟩,Z3198⟩,⟨⟨Z754,Z4724,Z754,Z754⟩,⟨Z1648,(R (R Z6744 u4 4) u68 68),Z1648,Z1648⟩,⟨Z2582,Z7835,Z2582,Z2582⟩,Z3319⟩,⟨⟨Z934,Z5075,Z934,Z934⟩,⟨(R u101 Z1937 101),(R (R Z6845 u4 4) u68 68),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2778 u38 38),Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1378 91),Z5599,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z7376,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4472,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1526,Z6310,Z1526,Z1526⟩,⟨Z2445,(R Z7607 u85 85),Z2445,Z2445⟩,Z3233⟩,⟨⟨Z793,Z4926,Z793,Z793⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6778 u4 4) u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2626,Z3417⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5106,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u101 Z1995 101),(R (R Z6869 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2832,Z3746⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4252,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1396 27),(R Z5780 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2353 u38 38),Z7447,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,(R Z4564 u36 36),Z671,Z671⟩,⟨Z1546,Z6534,Z1546,Z1546⟩,⟨Z2477,Z7746,Z2477,Z2477⟩,(R u56 Z3269 56)⟩,⟨⟨(R u72 Z818 72),Z4968,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1817,(R (R Z6797 u4 4) u68 68),Z1817,Z1817⟩,Z2662,Z3489⟩,⟨⟨(R u24 Z1106 24),Z5236,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2100 121),Z7057,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u56 (R u24 Z2869 24) 56),Z3787⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4320,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1447,(R (R Z5976 u4 4) u68 68),Z1447,Z1447⟩,⟨Z2379,Z7485,Z2379,Z2379⟩,Z3174⟩,⟨⟨(R u70 Z706 70),Z4632,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1586 91),Z6612,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2560,Z7783,Z2560,Z2560⟩,Z3291⟩,⟨⟨Z898,Z5026,Z898,Z898⟩,⟨(R u101 Z1889 101),(R (R (R Z6816 u4 4) u68 68) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2700,Z3604⟩,⟨⟨Z1194,Z5370,Z1194,Z1194⟩,⟨(R (R Z2165 u74 74) u108 108),Z7122,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2932 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4096,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5444 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),Z7317,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z544 91),Z4420,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1507,(R (R Z6022 u4 4) u68 68),Z1507,Z1507⟩,⟨Z2432,Z7558,Z2432,Z2432⟩,Z3202⟩,⟨⟨Z772,Z4905,Z772,Z772⟩,⟨(R Z1656 u88 88),(R (R Z6764 u4 4) u68 68),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2586,Z7841,Z2586,Z2586⟩,Z3326⟩,⟨⟨(R u91 Z967 91),Z5081,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R Z6850 u4 4) u68 68),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,Z2797,Z3670⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4180,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u91 Z1382 91),(R Z5612 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z7388,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z624,Z4512,Z624,Z624⟩,⟨Z1533,Z6364,Z1533,Z1533⟩,⟨Z2449,(R Z7625 u85 85),Z2449,Z2449⟩,Z3240⟩,⟨⟨(R Z801 u8 8),Z4937,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1761,(R (R Z6783 u4 4) u68 68),Z1761,Z1761⟩,Z2639,Z3443⟩,⟨⟨Z1063,Z5120,Z1063,Z1063⟩,⟨(R u101 Z1999 101),(R (R Z6873 u4 4) u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2852,Z3752⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z4268,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u27 Z1403 27),Z5817,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,Z7452,Z2358,Z2358⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z677 10),(R Z4584 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1551,Z6552,Z1551,Z1551⟩,⟨(R Z2486 u108 108),Z7757,(R Z2486 u108 108),(R Z2486 u108 108)⟩,(R u56 Z3273 56)⟩,⟨⟨Z822,Z4980,Z822,Z822⟩,⟨Z1856,(R (R Z6802 u4 4) u68 68),Z1856,Z1856⟩,Z2677,Z3521⟩,⟨⟨(R Z1120 u6 6),Z5316,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z2117,Z7068,Z2117,Z2117⟩,(R u56 (R u24 Z2875 24) 56),Z3829⟩⟩,⟨⟨⟨(R u72 (R u70 Z394 70) 72),Z4336,(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨Z1469,(R (R Z5990 u4 4) u68 68),Z1469,Z1469⟩,⟨Z2388,(R Z7491 u85 85),Z2388,Z2388⟩,Z3181⟩,⟨⟨Z713,Z4652,Z713,Z713⟩,⟨(R u91 Z1596 91),Z6692,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2564,Z7795,Z2564,Z2564⟩,Z3297⟩,⟨⟨Z908,Z5034,Z908,Z908⟩,⟨(R u101 Z1894 101),(R (R Z6831 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u37 Z2720 37),Z3620⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z5377 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2169 u74 74) u108 108),Z7133,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2937 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1329,Z5458,Z1329,Z1329⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7354,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z555 91),Z4436,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1512,Z6130,Z1512,Z1512⟩,⟨(R u44 Z2436 44),(R Z7579 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3206⟩,⟨⟨Z777,(R Z4911 u36 36),Z777,Z777⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6769 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2590,Z7852,Z2590,Z2590⟩,Z3384⟩,⟨⟨(R u91 Z979 91),Z5088,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1969 37),(R (R Z6854 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2803 u120 120),Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4200,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1387 91),(R Z5670 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z7395,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3074⟩,⟨⟨Z643,Z4528,Z643,Z643⟩,⟨Z1538,(R Z6410 u85 85),Z1538,Z1538⟩,⟨(R u44 Z2453 44),Z7695,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3258⟩,⟨⟨Z806,Z4946,Z806,Z806⟩,⟨(R Z1788 u36 36),(R (R Z6788 u4 4) u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2646,Z3449⟩,⟨⟨Z1068,Z5141,Z1068,Z1068⟩,⟨(R u56 Z2019 56),(R (R Z6877 u4 4) u68 68),(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R Z2856 u120 120),Z3763⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4284,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1423 91),Z5852,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,Z7465,Z2367,Z2367⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z684 10),Z4600,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1560 27),Z6560,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),Z7763,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3277⟩,⟨⟨(R u1 Z842 1),Z5005,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R Z6807 u4 4) u68 68) u85 85),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2687,Z3545⟩,⟨⟨(R u70 Z1141 70),Z5341,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7074,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u56 (R u24 Z2879 24) 56),Z3854⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),Z4360,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1494 u85 85),(R (R Z5997 u4 4) u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2404,Z7513,Z2404,Z2404⟩,Z3187⟩,⟨⟨Z725,Z4672,Z725,Z725⟩,⟨(R u24 Z1620 24),(R (R Z6734 u4 4) u68 68),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2571,Z7807,Z2571,Z2571⟩,Z3306⟩,⟨⟨Z922,Z5041,Z922,Z922⟩,⟨(R u101 Z1899 101),(R (R Z6836 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u101 Z2738 101),Z3637⟩,⟨⟨(R u24 Z1206 24),Z5397,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2214,Z7147,Z2214,Z2214⟩,(R u121 Z2942 121),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1357 u74 74),(R Z5542 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2278 37),Z7359,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4452,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1518,Z6254,Z1518,Z1518⟩,⟨(R u44 Z2441 44),(R Z7594 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3210⟩,⟨⟨Z783,Z4918,Z783,Z783⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6774 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2594,Z3390⟩,⟨⟨Z1019,(R Z5092 u36 36),Z1019,Z1019⟩,⟨(R u37 Z1974 37),(R (R Z6859 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 Z2811 56),Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4220,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1391 91),(R Z5761 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,(R Z7415 u85 85),Z2345,Z2345⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z666 u69 69),Z4548,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1542,Z6494,Z1542,Z1542⟩,⟨Z2465,Z7739,Z2465,Z2465⟩,Z3264⟩,⟨⟨(R u72 Z812 72),Z4957,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1812,(R (R Z6792 u4 4) u68 68),Z1812,Z1812⟩,(R u56 Z2652 56),Z3471⟩,⟨⟨(R u24 Z1099 24),Z5163,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z2058 u120 120),(R (R Z6881 u4 4) u68 68),(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u56 (R u24 Z2863 24) 56),Z3780⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4304,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1427 91),(R (R Z5968 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z7478,Z2374,Z2374⟩,Z3155⟩,⟨⟨(R u70 Z699 70),Z4620,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u27 Z1572 27),Z6572,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z7767,Z2537,Z2537⟩,(R u56 Z3281 56)⟩,⟨⟨(R Z878 u85 85),(R Z5018 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1882 37),(R (R (R Z6812 u4 4) u68 68) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2694 u120 120),Z3589⟩,⟨⟨(R u24 Z1151 24),(R Z5363 u36 36),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u10 Z2137 10),Z7090,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u57 Z2923 57),Z3862⟩⟩,⟨⟨⟨(R u10 Z471 10),Z4376,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1499 u85 85),(R (R Z6005 u4 4) u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2414,Z7525,Z2414,Z2414⟩,Z3194⟩,⟨⟨Z733,Z4692,Z733,Z733⟩,⟨(R u24 Z1626 24),(R (R Z6739 u4 4) u68 68),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2578,Z7811,Z2578,Z2578⟩,(R Z3314 u120 120)⟩,⟨⟨Z930,Z5064,Z930,Z930⟩,⟨(R u101 Z1933 101),(R (R Z6840 u4 4) u68 68),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u56 Z2754 56),Z3645⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),Z5420,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2221 u108 108),Z7163,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z2946,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4084 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5433 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2229 44),Z7299,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u10 Z482 10),Z4404,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1504,(R (R Z6016 u4 4) u68 68),Z1504,Z1504⟩,⟨Z2429,Z7540,Z2429,Z2429⟩,Z3199⟩,⟨⟨Z764,Z4728,Z764,Z764⟩,⟨(R Z1653 u88 88),(R (R Z6745 u4 4) u68 68),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2583,Z7836,Z2583,Z2583⟩,Z3321⟩,⟨⟨Z935,Z5076,Z935,Z935⟩,⟨(R u101 (R u70 Z1938 70) 101),(R (R Z6846 u4 4) u68 68),(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,Z2784,Z3665⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4160,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1379 91),Z5600,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),Z7383,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R Z4476 u36 36),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨Z1528,Z6320,Z1528,Z1528⟩,⟨(R u44 Z2446 44),(R Z7611 u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3234⟩,⟨⟨Z796,(R Z4927 u36 36),Z796,Z796⟩,⟨(R Z1737 u38 38),(R (R Z6779 u4 4) u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2627,Z3418⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5116,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u101 Z1996 101),(R (R Z6870 u4 4) u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2843,Z3747⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4256,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u27 Z1398 27),Z5789,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),Z7448,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z672 10),(R Z4568 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1547,Z6536,Z1547,Z1547⟩,⟨(R Z2483 u108 108),Z7754,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3270⟩,⟨⟨Z819,Z4970,Z819,Z819⟩,⟨Z1845,(R (R Z6798 u4 4) u68 68),Z1845,Z1845⟩,(R u56 Z2665 56),Z3495⟩,⟨⟨(R u24 Z1108 24),Z5247,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2102 121),Z7058,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u56 (R u24 Z2872 24) 56),Z3811⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),Z4324,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨Z1449,(R (R (R Z5978 u4 4) u68 68) u85 85),Z1449,Z1449⟩,⟨Z2380,Z7487,Z2380,Z2380⟩,Z3178⟩,⟨⟨Z707,Z4640,Z707,Z707⟩,⟨(R u91 Z1590 91),Z6618,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2561,Z7784,Z2561,Z2561⟩,Z3293⟩,⟨⟨Z901,Z5029,Z901,Z901⟩,⟨(R u101 Z1890 101),(R (R (R Z6817 u4 4) u68 68) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u37 Z2703 37),Z3613⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z5373 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7124,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2933 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4100,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5452,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),(R Z7324 u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z548 91),Z4424,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1509,(R (R Z6024 u4 4) u68 68),Z1509,Z1509⟩,⟨Z2433,Z7559,Z2433,Z2433⟩,Z3203⟩,⟨⟨Z773,Z4907,Z773,Z773⟩,⟨(R Z1657 u88 88),(R (R Z6765 u4 4) u68 68),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2587,Z7842,Z2587,Z2587⟩,Z3327⟩,⟨⟨(R u91 Z971 91),Z5082,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R (R Z6851 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2800 u120 120),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4184,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1383 91),(R Z5615 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z7390,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z639,(R Z4516 u36 36),Z639,Z639⟩,⟨Z1535,Z6370,Z1535,Z1535⟩,⟨Z2450,Z7691,Z2450,Z2450⟩,Z3245⟩,⟨⟨(R Z802 u8 8),(R Z4942 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1763,(R (R Z6784 u4 4) u68 68),Z1763,Z1763⟩,Z2641,Z3445⟩,⟨⟨Z1065,Z5127,Z1065,Z1065⟩,⟨(R u101 Z2000 101),(R (R Z6874 u4 4) u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2853 u120 120),Z3753⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z4272,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u27 Z1404 27),Z5820,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,Z7460,Z2361,Z2361⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z678 10),(R Z4588 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1552,Z6554,Z1552,Z1552⟩,⟨(R Z2487 u108 108),Z7759,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3274⟩,⟨⟨(R u72 Z823 72),Z4984,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R Z1865 u108 108),(R (R Z6803 u4 4) u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2681,Z3524⟩,⟨⟨(R u70 Z1138 70),(R Z5317 u36 36),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u44 Z2119 44),(R Z7069 u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u56 Z2876 56),Z3830⟩⟩,⟨⟨⟨(R (R u72 (R Z404 u68 68) 72) u88 88),Z4344,(R (R u72 (R Z404 u68 68) 72) u88 88),(R (R u72 (R Z404 u68 68) 72) u88 88)⟩,⟨Z1470,(R (R Z5992 u4 4) u68 68),Z1470,Z1470⟩,⟨Z2389,(R Z7492 u85 85),Z2389,Z2389⟩,Z3182⟩,⟨⟨(R u70 Z717 70),Z4656,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u91 Z1597 91),Z6712,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2567,Z7803,Z2567,Z2567⟩,Z3300⟩,⟨⟨Z909,Z5036,Z909,Z909⟩,⟨(R u101 Z1895 101),(R (R Z6833 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u101 Z2729 101),Z3632⟩,⟨⟨(R Z1199 u88 88),(R Z5379 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z7134,Z2170,Z2170⟩,(R u121 Z2939 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1351,Z5462,Z1351,Z1351⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7356,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z557 91),Z4440,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1513,Z6138,Z1513,Z1513⟩,⟨Z2437,(R Z7589 u85 85),Z2437,Z2437⟩,Z3207⟩,⟨⟨Z778,Z4912,Z778,Z778⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6770 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2591,Z3385⟩,⟨⟨(R u91 Z980 91),Z5089,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),(R (R Z6855 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2804,Z3696⟩⟩,⟨⟨⟨Z88,Z4204,Z88,Z88⟩,⟨(R u91 Z1388 91),Z5725,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z7397,Z2325,Z2325⟩,Z3089⟩,⟨⟨Z644,Z4532,Z644,Z644⟩,⟨Z1539,(R Z6412 u85 85),Z1539,Z1539⟩,⟨(R u44 Z2454 44),Z7696,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3259⟩,⟨⟨Z807,Z4952,Z807,Z807⟩,⟨Z1799,(R (R Z6789 u4 4) u68 68),Z1799,Z1799⟩,Z2647,Z3456⟩,⟨⟨Z1095,Z5142,Z1095,Z1095⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6878 u4 4) u68 68),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R Z2857 u120 120),Z3775⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4288,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1424 91),(R (R Z5958 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,Z7466,Z2368,Z2368⟩,(R u121 Z3144 121)⟩,⟨⟨Z687,Z4604,Z687,Z687⟩,⟨(R u27 Z1565 27),Z6562,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2523 121),Z7764,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u65 Z859 65),(R Z5012 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z6808 u4 4) u68 68) u85 85),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z2688,Z3564⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R Z5342 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 Z2131 44),Z7076,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u56 Z2880 56),Z3858⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4364,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1495 u85 85),(R (R Z5998 u4 4) u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2406,Z7516,Z2406,Z2406⟩,Z3188⟩,⟨⟨Z726,Z4676,Z726,Z726⟩,⟨(R u24 Z1621 24),(R (R (R Z6735 u4 4) u68 68) u85 85),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2573,Z7808,Z2573,Z2573⟩,Z3309⟩,⟨⟨Z924,Z5059,Z924,Z924⟩,⟨(R u101 Z1901 101),(R (R Z6837 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u101 Z2740 101),Z3639⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),Z5400,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2217 u108 108),Z7150,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2943 121),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1358 u74 74),Z5552,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2284 37),Z7371,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z4460,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨Z1519,Z6262,Z1519,Z1519⟩,⟨(R u44 Z2442 44),(R Z7595 u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3211⟩,⟨⟨Z784,Z4921,Z784,Z784⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6775 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2600,Z3412⟩,⟨⟨Z1030,Z5093,Z1030,Z1030⟩,⟨(R u101 Z1985 101),(R (R Z6860 u4 4) u68 68),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u56 Z2813 56),Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4224,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1392 91),(R Z5765 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,(R Z7422 u85 85),Z2348,Z2348⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z668 u69 69),Z4552,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1543,Z6496,Z1543,Z1543⟩,⟨Z2469,Z7742,Z2469,Z2469⟩,Z3265⟩,⟨⟨(R u72 Z814 72),Z4959,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1813,(R (R (R Z6793 u4 4) u68 68) u85 85),Z1813,Z1813⟩,(R u56 Z2654 56),Z3472⟩,⟨⟨Z1100,Z5180,Z1100,Z1100⟩,⟨(R u57 Z2067 57),(R (R Z6882 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 (R u24 Z2866 24) 56),Z3783⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4308,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u91 Z1428 91),(R (R Z5970 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z7480,Z2376,Z2376⟩,Z3158⟩,⟨⟨Z700,Z4621,Z700,Z700⟩,⟨(R u91 Z1580 91),Z6588,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z7768,Z2541,Z2541⟩,(R u56 Z3282 56)⟩,⟨⟨Z883,(R Z5019 u36 36),Z883,Z883⟩,⟨(R u37 Z1883 37),(R (R (R Z6813 u4 4) u68 68) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2695 u120 120),Z3595⟩,⟨⟨(R u24 Z1152 24),Z5364,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2148,(R Z7097 u85 85),Z2148,Z2148⟩,(R u57 Z2929 57),Z3864⟩⟩,⟨⟨⟨(R u10 Z472 10),Z4380,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1500,(R (R Z6006 u4 4) u68 68),Z1500,Z1500⟩,⟨Z2416,Z7526,Z2416,Z2416⟩,Z3195⟩,⟨⟨Z739,Z4700,Z739,Z739⟩,⟨Z1629,(R (R Z6740 u4 4) u68 68),Z1629,Z1629⟩,⟨Z2579,Z7816,Z2579,Z2579⟩,(R Z3315 u120 120)⟩,⟨⟨Z931,Z5065,Z931,Z931⟩,⟨(R u101 Z1934 101),(R (R Z6842 u4 4) u68 68),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u56 Z2764 56),Z3647⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),(R Z5421 u36 36),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2222,Z7166,Z2222,Z2222⟩,(R u57 Z2947 57),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5441,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),Z7306,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 Z484 10),Z4412,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1505,(R (R Z6018 u4 4) u68 68),Z1505,Z1505⟩,⟨Z2430,Z7545,Z2430,Z2430⟩,Z3200⟩,⟨⟨Z765,Z4732,Z765,Z765⟩,⟨(R Z1654 u88 88),(R (R Z6746 u4 4) u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2584,Z7837,Z2584,Z2584⟩,Z3323⟩,⟨⟨(R u27 Z945 27),Z5077,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1939 101),(R (R Z6847 u4 4) u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2786,Z3666⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4164,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1380 91),Z5602,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z7386,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨Z1529,Z6358,Z1529,Z1529⟩,⟨(R u44 Z2447 44),(R Z7621 u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3236⟩,⟨⟨(R Z798 u8 8),Z4928,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1752,(R (R (R Z6780 u4 4) u68 68) u85 85),Z1752,Z1752⟩,Z2630,Z3420⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5117 u36 36),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u101 Z1997 101),(R (R Z6871 u4 4) u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2847,Z3749⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z4260,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨(R u27 Z1400 27),Z5793,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),Z7449,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨Z674,(R Z4572 u36 36),Z674,Z674⟩,⟨Z1549,Z6538,Z1549,Z1549⟩,⟨(R Z2484 u108 108),Z7755,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3271⟩,⟨⟨(R u72 Z820 72),Z4972,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1847,(R (R Z6800 u4 4) u68 68),Z1847,Z1847⟩,Z2675,Z3517⟩,⟨⟨(R u24 Z1110 24),Z5261,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2106 121),Z7060,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u56 Z2873 56),Z3823⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z4328,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1455,(R (R (R Z5980 u4 4) u68 68) u85 85),Z1455,Z1455⟩,⟨Z2381,Z7488,Z2381,Z2381⟩,Z3179⟩,⟨⟨(R u70 Z711 70),Z4644,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u91 Z1591 91),Z6660,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2562,Z7786,Z2562,Z2562⟩,Z3294⟩,⟨⟨Z904,Z5030,Z904,Z904⟩,⟨(R u101 Z1891 101),(R (R Z6829 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u37 Z2710 37),Z3614⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z5375 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2167 u74 74) u108 108),Z7131,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2934 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4104,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1307,(R Z5454 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2239 44),Z7343,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z550 91),Z4428,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1510,(R (R Z6026 u4 4) u68 68),Z1510,Z1510⟩,⟨Z2434,Z7566,Z2434,Z2434⟩,Z3204⟩,⟨⟨Z774,Z4908,Z774,Z774⟩,⟨(R Z1658 u88 88),(R (R (R Z6766 u4 4) u68 68) u85 85),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2588,Z7849,Z2588,Z2588⟩,Z3339⟩,⟨⟨(R u91 Z973 91),Z5085,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1960 37),(R (R Z6852 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2801 u120 120),Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4188,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z1384 91),Z5657,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z7393,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3052⟩,⟨⟨Z640,Z4520,Z640,Z640⟩,⟨Z1536,Z6398,Z1536,Z1536⟩,⟨Z2451,Z7693,Z2451,Z2451⟩,Z3246⟩,⟨⟨(R Z803 u8 8),Z4943,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1765,(R (R Z6785 u4 4) u68 68),Z1765,Z1765⟩,Z2642,Z3446⟩,⟨⟨Z1066,(R Z5128 u36 36),Z1066,Z1066⟩,⟨Z2009,(R (R Z6875 u4 4) u68 68),Z2009,Z2009⟩,(R Z2854 u120 120),Z3756⟩⟩,⟨⟨⟨Z300,(R Z4276 u36 36),Z300,Z300⟩,⟨(R u91 Z1421 91),Z5850,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2365,Z7462,Z2365,Z2365⟩,(R u121 Z3138 121)⟩,⟨⟨Z681,Z4592,Z681,Z681⟩,⟨(R u27 Z1554 27),Z6556,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z7760,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u56 Z3275 56)⟩,⟨⟨Z830,Z4995,Z830,Z830⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z6804 u4 4) u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,Z2682,Z3525⟩,⟨⟨Z1139,Z5327,Z1139,Z1139⟩,⟨(R u44 Z2128 44),Z7071,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u56 (R u24 Z2877 24) 56),Z3835⟩⟩,⟨⟨⟨Z406,Z4348,Z406,Z406⟩,⟨Z1476,(R (R Z5994 u4 4) u68 68),Z1476,Z1476⟩,⟨Z2392,(R Z7493 u85 85),Z2392,Z2392⟩,Z3184⟩,⟨⟨(R Z720 u74 74),Z4664,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1598 91),(R (R Z6732 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,Z7804,Z2568,Z2568⟩,Z3302⟩,⟨⟨Z913,Z5039,Z913,Z913⟩,⟨(R u101 Z1896 101),(R (R Z6834 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u101 Z2732 101),Z3633⟩,⟨⟨(R u24 Z1202 24),(R Z5380 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2175 44),Z7135,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2940 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1355,Z5533,Z1355,Z1355⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7357,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z558 91),Z4444,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1515,Z6154,Z1515,Z1515⟩,⟨Z2439,(R Z7591 u85 85),Z2439,Z2439⟩,Z3208⟩,⟨⟨Z780,Z4913,Z780,Z780⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6771 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2592,Z3386⟩,⟨⟨Z989,Z5090,Z989,Z989⟩,⟨(R u37 Z1971 37),(R (R Z6857 u4 4) u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2805 u120 120),Z3726⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4212,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1389 91),Z5736,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z7401,Z2329,Z2329⟩,(R Z3099 u108 108)⟩,⟨⟨Z647,Z4536,Z647,Z647⟩,⟨Z1540,(R Z6418 u85 85),Z1540,Z1540⟩,⟨Z2463,Z7735,Z2463,Z2463⟩,Z3260⟩,⟨⟨(R u72 Z808 72),Z4953,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1800,(R (R Z6790 u4 4) u68 68),Z1800,Z1800⟩,(R u56 Z2648 56),Z3469⟩,⟨⟨(R u24 Z1096 24),(R Z5148 u36 36),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u72 Z2044 72),(R (R Z6879 u4 4) u68 68),(R u72 Z2044 72),(R u72 Z2044 72)⟩,Z2858,Z3776⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4292,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1425 91),(R (R Z5960 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2369,Z7467,Z2369,Z2369⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z690 10),Z4612,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1566 27),Z6564,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z7765,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u65 Z866 65),(R Z5013 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R Z6809 u4 4) u68 68) u85 85),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2689,Z3568⟩,⟨⟨Z1148,Z5352,Z1148,Z1148⟩,⟨(R u44 (R u10 Z2132 10) 44),(R Z7082 u85 85),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,(R u57 Z2915 57),Z3859⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4368,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,(R (R Z5999 u4 4) u68 68),Z1496,Z1496⟩,⟨Z2409,Z7522,Z2409,Z2409⟩,Z3192⟩,⟨⟨Z727,Z4684,Z727,Z727⟩,⟨Z1622,(R (R Z6737 u4 4) u68 68),Z1622,Z1622⟩,⟨Z2574,Z7809,Z2574,Z2574⟩,(R Z3311 u120 120)⟩,⟨⟨Z925,Z5060,Z925,Z925⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6838 u4 4) u68 68),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2748 u85 85),Z3642⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),Z5401,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2219 u108 108),Z7159,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2944 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1368 27),Z5587,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),Z7372,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4464,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1521,Z6264,Z1521,Z1521⟩,⟨Z2443,(R Z7604 u85 85),Z2443,Z2443⟩,Z3219⟩,⟨⟨Z787,Z4922,Z787,Z787⟩,⟨Z1712,(R (R Z6776 u4 4) u68 68),Z1712,Z1712⟩,Z2616,Z3413⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5102,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u101 Z1986 101),(R (R Z6861 u4 4) u68 68),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u56 Z2815 56),Z3743⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4228,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u91 Z1393 91),(R Z5771 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z7434,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z669 u69 69),(R Z4556 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1544,Z6510,Z1544,Z1544⟩,⟨Z2471,Z7744,Z2471,Z2471⟩,(R u56 Z3266 56)⟩,⟨⟨Z816,Z4965,Z816,Z816⟩,⟨Z1814,(R (R Z6795 u4 4) u68 68),Z1814,Z1814⟩,(R u56 Z2658 56),Z3475⟩,⟨⟨Z1102,Z5208,Z1102,Z1102⟩,⟨(R u121 Z2093 121),(R (R Z6883 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u56 Z2867 56),Z3784⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4312,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1429 91),(R (R Z5972 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z7481,Z2377,Z2377⟩,Z3172⟩,⟨⟨Z701,Z4624,Z701,Z701⟩,⟨(R u91 Z1584 91),Z6606,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,Z7772,Z2554,Z2554⟩,Z3283⟩,⟨⟨Z894,Z5021,Z894,Z894⟩,⟨(R u37 Z1885 37),(R (R (R Z6814 u4 4) u68 68) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2698 u120 120),Z3598⟩,⟨⟨(R u24 Z1158 24),Z5365,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2160,(R Z7099 u85 85),Z2160,Z2160⟩,(R u121 Z2930 121),Z3866⟩⟩,⟨⟨⟨(R u10 Z475 10),(R Z4384 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1501,(R (R Z6010 u4 4) u68 68),Z1501,Z1501⟩,⟨Z2418,Z7528,Z2418,Z2418⟩,Z3196⟩,⟨⟨Z751,Z4704,Z751,Z751⟩,⟨Z1635,(R (R Z6742 u4 4) u68 68),Z1635,Z1635⟩,⟨Z2580,Z7833,Z2580,Z2580⟩,(R Z3316 u120 120)⟩,⟨⟨Z932,Z5066,Z932,Z932⟩,⟨(R u101 (R u70 Z1935 70) 101),(R (R Z6843 u4 4) u68 68),(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,(R u56 Z2766 56),Z3651⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),Z5422,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 Z2224 44),Z7167,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2948 57),Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24597 ok24597)
