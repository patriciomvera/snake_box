import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s23247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 963856089681149980) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 7231817306008113594376) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389566549) (lf 12616957994) (lf 8389566549) (lf 8389566549))) (node (node (lf 9740061028098481635332) (lf 864783496760524840) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458745999) (lf 9371810775139363586092) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295802005) (lf 999883785980035084) (lf 14295802005) (lf 14295802005)) (node (lf 16980549821) (lf 130855172161606) (lf 16980549821) (lf 16980549821))) (node (node (lf 7822230218758660702340) (lf 1116994971498381370) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361316282518) (lf 882780298319126536) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 7231916388498450808846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260681)) (node (node (lf 52228882915343) (lf 1135043454868357240) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 846773490995847216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68726792429613) (lf 8781388854094412939290) (lf 68726792429613) (lf 68726792429613)) (lf 3195205))) (node (node (node (lf 1138823) (lf 963877532842246168) (lf 1138823) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 6420223629252828135454) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794255) (lf 999873890375516168) (lf 1794255) (lf 1794255)) (node (lf 974951) (lf 15838576682) (lf 974951) (lf 974951))) (node (node (lf 1269899) (lf 837764098019508268) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 837768493180338228) (lf 11879702701) (lf 11879702701)) (node (lf 14430150857) (lf 344076) (lf 14430150857) (lf 14430150857)) (lf 9445881521099733975230)) (node (node (lf 1677910037) (lf 1144019867797536832) (lf 1677910037) (lf 1677910037)) (node (lf 16711622825) (lf 98416625664012) (lf 16711622825) (lf 16711622825)) (node (lf 15772459235) (lf 130851414065166) (lf 15772459235) (lf 15772459235)) (lf 3227925)) (node (node (lf 4362313753) (lf 83570400690200) (lf 4362313753) (lf 4362313753)) (node (lf 12819226783) (lf 1112519962998456388) (lf 12819226783) (lf 12819226783)) (node (lf 69826438324271) (lf 8781496940485470027802) (lf 69826438324271) (lf 69826438324271)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 878296495806578716) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350181) (lf 9298023791147809767454) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695943) (lf 8707745983091911983112) (lf 1695943) (lf 1695943)) (node (lf 8523833403) (lf 8707863098672456384560) (lf 8523833403) (lf 8523833403))) (node (node (lf 1450127) (lf 878300895061114926) (lf 1450127) (lf 1450127)) (node (lf 1466515) (lf 963875879816708160) (lf 1466515) (lf 1466515)) (node (lf 6376087635) (lf 999906875724562444) (lf 6376087635) (lf 6376087635)) (lf 70926889590849)) (node (node (lf 102815008776339) (lf 1035945575126450262) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 891794098066341908) (lf 1548349) (lf 1548349)) (node (lf 134706081079461) (lf 90169885884436) (lf 134706081079461) (lf 134706081079461)) (lf 3408169)) (node (node (lf 55528357437477) (lf 9371702679952213475356) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231151800) (lf 666607512983797768) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 70926084202605) (lf 8781713113267584204826) (lf 70926084202605) (lf 70926084202605)) (lf 3424615))) (node (node (node (lf 1543626759) (lf 878294296917508126) (lf 1543626759) (lf 1543626759)) (node (lf 129754184655012) (lf 1134999473396383784) (lf 129754184655012) (lf 129754184655012)) (node (lf 14295916691) (lf 9529573388) (lf 14295916691) (lf 14295916691)) (node (lf 14020102025499227619388) (lf 108864805060676) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 83417800140907063963435012) (lf 1035935128759353396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516147) (lf 136347495825504) (lf 516147) (lf 516147)) (node (lf 14631469212) (lf 17180917772) (lf 14631469212) (lf 14631469212)) (lf 141304291885248)) (node (node (lf 4093878285) (lf 138551552344160) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187765) (lf 90163376373796) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108016365720617126) (lf 103364025614356) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506485)) (node (node (lf 6641602578041397330052) (lf 837755300114546716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 8707502788712033533960) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007219) (lf 8707745998485074772004) (lf 2007219) (lf 2007219)) (lf 3506547)))) (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 85769423945756) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 8707556831907562078216) (lf 13490512009) (lf 13490512009)) (node (lf 16980582645) (lf 999906875724562474) (lf 16980582645) (lf 16980582645))) (node (node (lf 9740205152083657170948) (lf 107213658783784) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176731410574) (lf 94565516967980) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443416725) (lf 90162772344844) (lf 16443416725) (lf 16443416725)) (node (lf 70927023726687) (lf 140752387571806) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2080579607) (lf 963875882702389312) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 999873890375589896) (lf 8120639541) (lf 8120639541)) (node (lf 1004422578034032798) (lf 103363622961166) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244301)) (node (node (lf 855771350710796430) (lf 5829873772398985314328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 11811577904) (lf 8523358271) (lf 8523358271)) (node (lf 130307900350637) (lf 882790193923702810) (lf 130307900350637) (lf 130307900350637)) (lf 3162439))) (node (node (node (lf 1204363) (lf 1035935126880305176) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 7895981169550786134046) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925315) (lf 7231916385199915925512) (lf 1925315) (lf 1925315)) (node (lf 2023655) (lf 103365904662576) (lf 2023655) (lf 2023655))) (node (node (lf 9887652997285959254020) (lf 878307491996762156) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751766697) (lf 9371810779537410097204) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430052505) (lf 882802288551657484) (lf 14430052505) (lf 14430052505)) (lf 70927023841401)) (node (node (lf 10268876937) (lf 109958679560259) (lf 10268876937) (lf 10268876937)) (node (lf 67624059232299) (lf 122057803939852) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876069) (lf 693635709294297108) (lf 1876069) (lf 1876069)) (lf 3195163)) (node (node (lf 1297071879068287000) (lf 7822131141761518780444) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362592317) (lf 13289021510) (lf 4362592317) (lf 4362592317)) (node (lf 110620845065368920025317422) (lf 8707745992987516633114) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 837755301926486044) (lf 4630683653) (lf 4630683653)) (node (lf 59927477755949) (lf 1144001175227203614) (lf 59927477755949) (lf 59927477755949)) (node (lf 14966972615) (lf 8707754990291166740488) (lf 14966972615) (lf 14966972615)) (node (lf 16980599003) (lf 140749300564016) (lf 16980599003) (lf 16980599003))) (node (node (lf 1543675923) (lf 1026927929101942830) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1116998268757999680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827035) (lf 1153029265336860684) (lf 1827035) (lf 1827035)) (lf 70926621089889)) (node (node (lf 8043618172539944263818) (lf 1135024763170685014) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 16577101844) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008066820260004) (lf 999880487445282836) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195179)) (node (node (lf 88255274414894044227608610) (lf 7822194192156302082076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 846751500762972168) (lf 565315) (lf 565315)) (node (lf 13577380161132323242032) (lf 11006197796) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3195245))) (node (node (node (lf 9597689991) (lf 900806796221415454) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 7084333445201925619756) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 792714901499052044) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224768189) (lf 8707863109667572662340) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 83418980840616371656237060) (lf 1135006071473012788) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564857) (lf 1144050653250650208) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 81373390077966) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 12684861595) (lf 1117018061242564708) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 999889283538378788) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 8781532965983954173972) (lf 7315742763) (lf 7315742763)) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 7822284264148849655836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 666607514460258312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023603) (lf 129753378816036) (lf 2023603) (lf 2023603)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 756688309610414104) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 1026906484464451612) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646729) (lf 8191093033839028895752) (lf 1646729) (lf 1646729)) (node (lf 16980549861) (lf 1153029265336860714) (lf 16980549861) (lf 16980549861))) (node (node (lf 13490135177) (lf 107213658914856) (lf 13490135177) (lf 13490135177)) (node (lf 62125695688745) (lf 1116987273641852972) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 999889283538255884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304358985967) (lf 140753461313646) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10268893331) (lf 1026927930309902400) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 9127780360) (lf 12953526453) (lf 12953526453)) (node (lf 9371950412022486253726) (lf 107761669537806) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162383)) (node (node (lf 999903581552427150) (lf 711652310450946072) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341855) (lf 12616958003) (lf 8523341855) (lf 8523341855)) (node (lf 130307833233580) (lf 1071941381091835930) (lf 130307833233580) (lf 130307833233580)) (lf 3162443))) (node (node (node (lf 1597587) (lf 1134990678310223896) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 7084333437505344225310) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053962173398139018) (lf 8707655911099364409352) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 13872528070710259515448) (lf 107763951239216) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9961593105863866925062) (lf 1035935128222482476) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466419) (lf 864793389479493690) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 1062946276330831884) (lf 16711852185) (lf 16711852185)) (lf 70927023808625)) (node (node (lf 50031738724379) (lf 116561319559252) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 891790796242968590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13134604257418382426148) (lf 8191048004439824875540) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178785)) (node (node (lf 2885984291) (lf 9150296715071022415900) (lf 2885984291) (lf 2885984291)) (node (lf 70922862567473) (lf 15838576691) (lf 70922862567473) (lf 70922862567473)) (node (lf 140203773452463) (lf 108861986488346) (lf 140203773452463) (lf 140203773452463)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 954870333855924252) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 8412490009113151242280) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972559) (lf 8781650052977196253192) (lf 14966972559) (lf 14966972559)) (node (lf 17114816699) (lf 8781532987974186729532) (lf 17114816699) (lf 17114816699))) (node (node (lf 10403094675) (lf 1135014320159031342) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1135012667536048192) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070931) (lf 1071965570347876364) (lf 14967070931) (lf 14967070931)) (lf 116061638510497148122693696)) (node (node (lf 1946378261) (lf 125353654517856) (lf 1946378261) (lf 1946378261)) (node (lf 35738221977645) (lf 792718200235491354) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820014244) (lf 1153002877057581076) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408175)) (node (node (lf 99517145063587) (lf 9297933718055750565916) (lf 99517145063587) (lf 99517145063587)) (node (lf 1728707) (lf 9126903816) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 8191147092427720228900) (lf 958515) (lf 958515)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 107212987695134) (lf 11208351879) (lf 11208351879)) (node (lf 61027123601455) (lf 9150395803058917769260) (lf 61027123601455) (lf 61027123601455)) (node (lf 14295916741) (lf 999880487445102604) (lf 14295916741) (lf 14295916741)) (node (lf 141304224719085) (lf 140750642741316) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86321931657349) (lf 878307492936286266) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 135800021213210) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 84671925010446) (lf 69825498701911) (lf 69825498701911)) (lf 3416479)) (node (node (lf 2080595991) (lf 1135033563021803622) (lf 2080595991) (lf 2080595991)) (node (lf 106115557073053) (lf 16577232932) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906726115) (lf 122055723565076) (lf 15906726115) (lf 15906726115)) (lf 3391803)) (node (node (lf 6912548903) (lf 9150449837458353291292) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 7305577260705321746440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 882802288551657514) (lf 1859795) (lf 1859795)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 837753102903230488) (lf 1138821) (lf 1138821)) (node (lf 792726454291169416) (lf 1116978477548830748) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 647179) (lf 9445471630853560107016) (lf 647179) (lf 647179)) (node (lf 16443547829) (lf 1071965570347876394) (lf 16443547829) (lf 16443547829))) (node (node (lf 122891) (lf 1135014319756378152) (lf 122891) (lf 122891)) (node (lf 11216124826914795126824) (lf 1035923578652721198) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967038103) (lf 103358119886860) (lf 14967038103) (lf 14967038103)) (lf 140204578824415)) (node (node (lf 14429642899) (lf 1116998270033264704) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 1152996279987888136) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 108861181181966) (lf 6913040483) (lf 6913040483)) (lf 3293455)) (node (node (lf 6509813789) (lf 783709904489005080) (lf 6509813789) (lf 6509813789)) (node (lf 17114341567) (lf 13154803780) (lf 17114341567) (lf 17114341567)) (node (lf 1957999) (lf 8781442897289941483546) (lf 1957999) (lf 1957999)) (lf 3342667))) (node (node (node (lf 872488965) (lf 711654512359882780) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 7822284265248361283614) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302181903) (lf 8707709954294892953608) (lf 5302181903) (lf 5302181903)) (node (lf 1153058410315284664) (lf 108863462883376) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745353871) (lf 1116999921515298860) (lf 11745353871) (lf 11745353871)) (node (lf 417811) (lf 102262098362426) (lf 417811) (lf 417811)) (node (lf 136353804877976) (lf 12616957964) (lf 136353804877976) (lf 136353804877976)) (lf 70927023743041)) (node (node (lf 85232590957988797898440714) (lf 1144030862913814612) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004373065261234) (lf 1062947927880466446) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 130307497681093) (lf 9445426601454356086804) (lf 130307497681093) (lf 130307497681093)) (lf 3195173)) (node (node (lf 15235063971) (lf 7379454319987958022172) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744829) (lf 15973376110) (lf 141300197744829) (lf 141300197744829)) (node (lf 1076488969238724782) (lf 8781650062872800903194) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3391845))) (node (node (node (lf 1105927) (lf 85771236016156) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 9371810772940340330536) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 9445795890026731372552) (lf 5839167571) (lf 5839167571)) (node (lf 2072701) (lf 129754989428796) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 878307492533633076) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 963880278936961096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846119067) (lf 1071978764487606284) (lf 16846119067) (lf 16846119067)) (lf 141304358969537)) (node (node (lf 33537051025429) (lf 13087146080) (lf 33537051025429) (lf 33537051025429)) (node (lf 95507501207548606221221916) (lf 12013748250) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 131407143526567) (lf 8707655917696434176020) (lf 131407143526567) (lf 131407143526567)) (lf 3375413)) (node (node (lf 125905692598437) (lf 810733701276532764) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868501719538221060) (lf 5460875831733246869512) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023669) (lf 7305757420083579682852) (lf 2023669) (lf 2023669)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 878296496611885096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 8412580083304722071596) (lf 61026049810447) (lf 61026049810447)) (node (lf 1745093) (lf 84665214124044) (lf 1745093) (lf 1745093)) (node (lf 141304224653501) (lf 122059079008326) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 117110136348821) (lf 107214866743354) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 1112470480947937288) (lf 1564823) (lf 1564823)) (node (lf 69825364451415) (lf 846754799298101262) (lf 69825364451415) (lf 69825364451415)) (lf 3383707)) (node (node (lf 6375596055) (lf 138547794247792) (lf 6375596055) (lf 6375596055)) (node (lf 139100905971869) (lf 417834) (lf 139100905971869) (lf 139100905971869)) (node (lf 1941613) (lf 130851816718356) (lf 1941613) (lf 1941613)) (lf 3309885)) (node (node (lf 11342766215) (lf 8412670146501176623132) (lf 11342766215) (lf 11342766215)) (node (lf 7896134315035445444742) (lf 8781316786604770230280) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121131109) (lf 1062946276330831914) (lf 8121131109) (lf 8121131109)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 9150548916650155622428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 7305604282303086018568) (lf 13490512069) (lf 13490512069)) (node (lf 8389566517) (lf 1062952873400696874) (lf 8389566517) (lf 8389566517))) (node (node (lf 9740205143286557491204) (lf 878307491728326696) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 855780697969049742) (lf 963864884700430380) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443416725) (lf 10334978060) (lf 16443416725) (lf 16443416725)) (node (lf 16980484285) (lf 140750776959046) (lf 16980484285) (lf 16980484285))) (node (node (lf 7822230220957683957892) (lf 1144021520219095098) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 882803942382665736) (lf 1515577) (lf 1515577)) (node (lf 105785658223678075989245982) (lf 8191147080333092323342) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326217)) (node (node (lf 122606218076303) (lf 1135043458626453624) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 882803945067020336) (lf 1564735) (lf 1564735)) (node (lf 13429734148749317144620) (lf 9445471640749164757018) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227973))) (node (node (node (lf 1204359) (lf 83572212629528) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 7084306415907579953182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925327) (lf 9127149576) (lf 1925327) (lf 1925327)) (node (lf 974935) (lf 15972810794) (lf 974935) (lf 974935))) (node (node (lf 1206980094170578948) (lf 837764093187670060) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106114751783081) (lf 9150422829054728552500) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868629) (lf 129749620178956) (lf 16711868629) (lf 16711868629)) (lf 9445881518900173848766)) (node (node (lf 1677910025) (lf 1144021520621748288) (lf 1677910025) (lf 1677910025)) (node (lf 16711622809) (lf 135800021008396) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 140747018862606) (lf 15772475619) (lf 15772475619)) (lf 3227927)) (node (node (lf 6509797401) (lf 1116976278525444120) (lf 6509797401) (lf 6509797401)) (node (lf 17114325167) (lf 1153029268759904324) (lf 17114325167) (lf 17114325167)) (node (lf 69826438291503) (lf 7305793443383040573466) (lf 69826438291503) (lf 69826438291503)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 783712106397941788) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 900806794409476126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 9445615746041636225032) (lf 1827023) (lf 1827023)) (node (lf 8255266875) (lf 8781650074967428808752) (lf 8255266875) (lf 8255266875))) (node (node (lf 1450121) (lf 878304193596047406) (lf 1450121) (lf 1450121)) (node (lf 1482805) (lf 963875880890449984) (lf 1482805) (lf 1482805)) (node (lf 8255168603) (lf 13153894412) (lf 8255168603) (lf 8255168603)) (lf 70926889525345)) (node (node (lf 120409073901723) (lf 117657073221718) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026805) (lf 9932529684) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497435301) (lf 8707601874500905631764) (lf 130307497435301) (lf 130307497435301)) (lf 3457321)) (node (node (lf 55528894308389) (lf 6420241642551826022428) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231151792) (lf 693629111150673928) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 62129856946225) (lf 792723697592254500) (lf 62129856946225) (lf 62129856946225)) (lf 3457383))) (node (node (node (lf 4764852231) (lf 810734803673841694) (lf 4764852231) (lf 4764852231)) (node (lf 129754989985965) (lf 1144006672785342504) (lf 129754989985965) (lf 129754989985965)) (node (lf 14430134419) (lf 1062927584632881164) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 8707755023276515573828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83418980732527781374738436) (lf 98965375549492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 417831) (lf 138546787516512) (lf 417831) (lf 417831)) (node (lf 16913219740) (lf 1153052355081388044) (lf 16913219740) (lf 16913219740)) (lf 141304291852480)) (node (node (lf 33537050976269) (lf 139647305891936) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 792723697793630244) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925227) (lf 8707709960891962720276) (lf 1925227) (lf 1925227)) (lf 3522869)) (node (node (lf 8412526040113757855906) (lf 9150422815860589019164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276696404162) (lf 9445372551661757775880) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2056439) (lf 108862657576996) (lf 2056439) (lf 2056439)) (lf 3539315)))) (node (node (node (node (lf 286727) (lf 3277185) (lf 286727) (lf 286727)) (node (lf 10920724719606218145828) (lf 1116978477548699676) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646789) (lf 738665108498317320) (lf 1646789) (lf 1646789)) (node (lf 16712114405) (lf 13153894442) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268778631) (lf 1026927928699289640) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664227982) (lf 1116987273641721900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 792723697592205324) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634747966) (lf 8781713150650979549278) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 5838675991) (lf 963877535526600768) (lf 5838675991) (lf 5838675991)) (node (lf 4362543145) (lf 999873892053663752) (lf 4362543145) (lf 4362543145)) (node (lf 1144036915530088606) (lf 8707709957593427836942) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3260685)) (node (node (lf 999886538786652302) (lf 7084252369413516525592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228341791) (lf 12013928496) (lf 4228341791) (lf 4228341791)) (node (lf 139104127639725) (lf 999883785980166170) (lf 139104127639725) (lf 139104127639725)) (lf 3211591))) (node (node (node (lf 1335435) (lf 83572212760600) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 774706003769131038) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 7305703361494888349704) (lf 1925339) (lf 1925339)) (node (lf 2023639) (lf 8707709976285125509168) (lf 2023639) (lf 2023639))) (node (node (lf 1171471) (lf 94567328907308) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 963869283820683316) (lf 11879686313) (lf 11879686313)) (node (lf 16711868569) (lf 891809487940616204) (lf 16711868569) (lf 16711868569)) (lf 70927023841393)) (node (node (lf 12416393365) (lf 1135017070347386952) (lf 12416393365) (lf 12416393365)) (node (lf 34638576050203) (lf 1466380) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930162520133) (lf 6493947549655459119124) (lf 59930162520133) (lf 59930162520133)) (lf 3244315)) (node (node (lf 1297089471254331416) (lf 7895918118056491204636) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362592305) (lf 16577511494) (lf 4362592305) (lf 4362592305)) (node (lf 110621361578709332567638062) (lf 8781532969282489057306) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3162463))) (node (node (node (lf 4630814725) (lf 864776899690758172) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 1144001175227334686) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714439) (lf 8781541966586139164680) (lf 16040714439) (lf 16040714439)) (node (lf 16980598971) (lf 7305793462074738245692) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812111379) (lf 1035935128356700206) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 1135012667535917120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794259) (lf 999907975236206604) (lf 1794259) (lf 1794259)) (lf 70926621089857)) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 738675004706947098) (lf 68723570860085) (lf 68723570860085)) (node (lf 1062975421309026468) (lf 9932455956) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244331)) (node (node (lf 88255274378863047984037892) (lf 8412490002516081475612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 882780298318807048) (lf 581699) (lf 581699)) (node (lf 1657395039200722992) (lf 1062939679261016100) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3260781))) (node (node (node (lf 10134560903) (lf 954849991749959710) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349391) (lf 783720899605282860) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135043605) (lf 846758097832804364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599021) (lf 8781650085962545086532) (lf 16980599021) (lf 16980599021))) (node (node (lf 86321931657363) (lf 1135014320561684532) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515687) (lf 1144052852273938528) (lf 1515687) (lf 1515687)) (node (lf 53332690034775) (lf 9445399576558056931342) (lf 53332690034775) (lf 53332690034775)) (lf 3227907)) (node (node (lf 12684861589) (lf 1117018065000661092) (lf 12684861589) (lf 12684861589)) (node (lf 106115557138605) (lf 11006271524) (lf 106115557138605) (lf 106115557138605)) (node (lf 8255299691) (lf 9445615752638705991700) (lf 8255299691) (lf 8255299691)) (lf 3473719)) (node (node (lf 8412526040113757855876) (lf 864776896805077020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276495052932) (lf 6493920521460625080328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056419) (lf 130852890460196) (lf 2056419) (lf 2056419)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 878294296514854936) (lf 548899) (lf 548899)) (node (lf 101716705222821) (lf 9150611967044938924060) (lf 101716705222821) (lf 101716705222821)) (node (lf 647235) (lf 90169080578056) (lf 647235) (lf 647235)) (node (lf 16980549845) (lf 999907975236206634) (lf 16980549845) (lf 16980549845))) (node (node (lf 13490266249) (lf 1116985075893731368) (lf 13490266249) (lf 13490266249)) (node (lf 62126769446959) (lf 1144008871808729132) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967038163) (lf 11006148620) (lf 14967038163) (lf 14967038163)) (lf 141304358887647)) (node (node (lf 10671562903) (lf 1035935129564659776) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 16577003528) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 8707745986390446866446) (lf 8657838175) (lf 8657838175)) (lf 3211535)) (node (node (lf 8191210140077751713934) (lf 711652311524687896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 12617932860) (lf 12953575611) (lf 12953575611)) (node (lf 138554371817644) (lf 7231916395095520575514) (lf 138554371817644) (lf 138554371817644)) (lf 3195211))) (node (node (node (lf 1597603) (lf 1135014318682636312) (lf 1597603) (lf 1597603)) (node (lf 59926672416811) (lf 783713204097630238) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 7231970428395444469768) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583224) (lf 8707746005082144538672) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 9961593105864873598986) (lf 94567329038380) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 434227) (lf 864793390553235514) (lf 434227) (lf 434227)) (node (lf 16711753881) (lf 1071953475719790604) (lf 16711753881) (lf 16711753881)) (lf 70927023808609)) (node (node (lf 85231410240267290920763402) (lf 116561319690324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124557991190806554) (lf 9529876494) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13134568224772871192612) (lf 84672327663636) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3211553)) (node (node (lf 2886000675) (lf 9371657643955939688476) (lf 2886000675) (lf 2886000675)) (node (lf 8657575997) (lf 15839158380) (lf 8657575997) (lf 8657575997)) (node (lf 140203773255855) (lf 8707755000186771390490) (lf 140203773255855) (lf 140203773255855)) (lf 3473761))) (node (node (node (lf 11074183301) (lf 85771235885084) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723149) (lf 774711502401011752) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714383) (lf 129751499767816) (lf 16040714383) (lf 16040714383)) (node (lf 16846250171) (lf 108864268189756) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 1144021519413788718) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 1144019866925006912) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846151899) (lf 1153030364848504844) (lf 16846151899) (lf 16846151899)) (lf 116061638510494949099438144)) (node (node (lf 1946378253) (lf 125357412614240) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977629) (lf 1112496870435356698) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 7231916391796985692180) (lf 1892455) (lf 1892455)) (lf 3178801)) (node (node (lf 99517413499043) (lf 6862972507520915324956) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 1062924286097981448) (lf 1859779) (lf 1859779)) (node (lf 1007699) (lf 96768029491236) (lf 1007699) (lf 1007699)) (lf 3309935))) (node (node (node (lf 13355835527) (lf 1035914785042776094) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 837764095133827116) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916693) (lf 9932275724) (lf 14295916693) (lf 14295916693)) (node (lf 17249050869) (lf 8781713136357328388164) (lf 17249050869) (lf 17249050869))) (node (node (lf 99516339658901) (lf 900822189384204346) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466535) (lf 98415417589768) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 7231862345302922264590) (lf 53332690001951) (lf 53332690001951)) (lf 3449251)) (node (node (lf 2080595983) (lf 1144040762276560998) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472877) (lf 96760446189610) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846266603) (lf 8707863083279293595668) (lf 16846266603) (lf 16846266603)) (lf 3522875)) (node (node (lf 6912598055) (lf 900805693824106524) (lf 6912598055) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 8191020976244990836744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 891809487940616234) (lf 1859763) (lf 1859763)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 864774700667502616) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 1144000075715706908) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876635) (lf 792708304429465608) (lf 876635) (lf 876635)) (node (lf 16443416757) (lf 14898937898) (lf 16443416757) (lf 16443416757))) (node (node (lf 221195) (lf 1144021519011135528) (lf 221195) (lf 221195)) (node (lf 11216124835161333678124) (lf 95665028595758) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122609976631495) (lf 107756703268876) (lf 122609976631495) (lf 122609976631495)) (lf 140203773386943)) (node (node (lf 14429708439) (lf 1116999922857476160) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 1152996279988445192) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 122055320911886) (lf 7181475939) (lf 7181475939)) (lf 3326223)) (node (node (lf 4362330137) (lf 810731502253277208) (lf 4362330137) (lf 4362330137)) (node (lf 12819325103) (lf 16577495108) (lf 12819325103) (lf 12819325103)) (node (lf 69826572574823) (lf 7231970438291049119770) (lf 69826572574823) (lf 69826572574823)) (lf 3375445))) (node (node (node (lf 1409359877) (lf 756690508633669660) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 864777996316704798) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449862223) (lf 7305793433487435923464) (lf 7449862223) (lf 7449862223)) (node (lf 8523849851) (lf 8707755012281399296048) (lf 8523849851) (lf 8523849851))) (node (node (lf 7600842271574514024582) (lf 1135001673426501676) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 1144016568390123578) (lf 1482931) (lf 1482931)) (node (lf 136353804779672) (lf 1062952873400696844) (lf 136353804779672) (lf 136353804779672)) (lf 70927023611969)) (node (node (lf 85232590957989897410068490) (lf 117657073090646) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150620029082) (lf 1112518859862933518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307497681061) (lf 738671705568083988) (lf 130307497681061) (lf 130307497681061)) (lf 3227941)) (node (node (lf 1351717) (lf 7822176177757792567324) (lf 1351717) (lf 1351717)) (node (lf 141300197728433) (lf 17180917811) (lf 141300197728433) (lf 141300197728433)) (node (lf 1144045712696787118) (lf 129752707727386) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3457381))) (node (node (node (lf 1006706695) (lf 107212853608476) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 1035920280117837864) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107603027) (lf 846754799297871884) (lf 6107603027) (lf 6107603027)) (node (lf 68727732019261) (lf 130854501072956) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 46730922074131) (lf 98965375418420) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857885867424759972) (lf 109958679756872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980336797) (lf 1153043558988234764) (lf 16980336797) (lf 16980336797)) (lf 141304224751809)) (node (node (lf 33537051025421) (lf 136348770959456) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899919622172) (lf 10335739930) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1108016365720846534) (lf 8781442893991406600212) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391797)) (node (node (lf 125906229469349) (lf 810733702350274588) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 6936615357632695353352) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056437) (lf 103365099356196) (lf 2056437) (lf 2056437)) (lf 3359091))) (node (node (node (lf 1122313) (lf 878297596123529256) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 864785693971841068) (lf 61026049777679) (lf 61026049777679)) (node (lf 2007253) (lf 792718200033984524) (lf 2007253) (lf 2007253)) (node (lf 17249050813) (lf 8707863110767084290118) (lf 17249050813) (lf 17249050813))) (node (node (lf 6641530511650192507012) (lf 1035935129162006586) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 693629112828510216) (lf 2023615) (lf 2023615)) (node (lf 52232909938719) (lf 882783596853936142) (lf 52232909938719) (lf 52232909938719)) (lf 3178761)) (node (node (lf 4228112399) (lf 138551552344176) (lf 4228112399) (lf 4228112399)) (node (lf 139100905906333) (lf 974890) (lf 139100905906333) (lf 139100905906333)) (node (lf 68727060930661) (lf 140747421515796) (lf 68727060930661) (lf 68727060930661)) (lf 3350935)) (node (node (lf 15503532199) (lf 9150539909450900865052) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 9445399573259522048008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121131093) (lf 1071953475719790634) (lf 8121131093) (lf 8121131093)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 9371909845535072895004) (lf 1384489) (lf 1384489)) (node (lf 1646791) (lf 8191047997842755108872) (lf 1646791) (lf 1646791)) (node (lf 7852564565) (lf 1071960072789655594) (lf 7852564565) (lf 7852564565))) (node (node (lf 9740205152082650513412) (lf 963877533915988008) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176731410598) (lf 9371909854331165917228) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443416773) (lf 1062934181702746124) (lf 16443416773) (lf 16443416773)) (node (lf 9445872513900345131196) (lf 129757271130206) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7822230220957885309060) (lf 900825487919087680) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 882780301741817864) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 96766553096206) (lf 140202699579551) (lf 140202699579551)) (lf 3178765)) (node (node (lf 122606218043535) (lf 1144050654123114616) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 1112496871911751728) (lf 4362592315) (lf 4362592315)) (node (lf 13429788193594314407980) (lf 792718200034115610) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293509))) (node (node (node (lf 1335431) (lf 1026904287253135384) (lf 1335431) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 756691606333358110) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695883) (lf 1062924286098227208) (lf 1695883) (lf 1695883)) (node (lf 2040055) (lf 17180917802) (lf 2040055) (lf 2040055))) (node (node (lf 1206988890263601156) (lf 878304193461829676) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702697) (lf 864790090944610356) (lf 11879702697) (lf 11879702697)) (node (lf 14430150809) (lf 130849266024460) (lf 14430150809) (lf 14430150809)) (lf 9408965512754617893054)) (node (node (lf 1677893641) (lf 109960491696200) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 107764152565772) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 9445795893325266255886) (lf 15504007331) (lf 15504007331)) (lf 3277079)) (node (node (lf 6510092317) (lf 6862900449926877265948) (lf 6510092317) (lf 6510092317)) (node (lf 17114325151) (lf 1153057307447263300) (lf 17114325151) (lf 17114325151)) (node (lf 110621361578709332567834702) (lf 8191237158922709663770) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 878297595318222876) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 963857189192777758) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958095) (lf 8191246156226359771144) (lf 1958095) (lf 1958095)) (node (lf 17114833147) (lf 129754184122416) (lf 17114833147) (lf 17114833147))) (node (node (lf 11812323464) (lf 878307492130979886) (lf 11812323464) (lf 11812323464)) (node (lf 33538930286629) (lf 1026926274868412480) (lf 33538930286629) (lf 33538930286629)) (node (lf 6376087579) (lf 1062957271447273484) (lf 6376087579) (lf 6376087579)) (lf 70926889525313)) (node (node (lf 6862900449933387776138) (lf 117660831318102) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026797) (lf 12013699092) (lf 35738222026797) (lf 35738222026797)) (node (lf 134705543946405) (lf 792714901499232276) (lf 134705543946405) (lf 134705543946405)) (lf 3522857)) (node (node (lf 55528894341157) (lf 6862963500321660567580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119024) (lf 738665108095467528) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 70926084202545) (lf 882795691481841700) (lf 70926084202545) (lf 70926084202545)) (lf 3539303))) (node (node (node (lf 4764917767) (lf 864777999202385950) (lf 4764917767) (lf 4764917767)) (node (lf 129754989961380) (lf 9298275998224501112872) (lf 129754989961380) (lf 129754989961380)) (node (lf 8043744303020015894674) (lf 1152999578522468364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141304224768237) (lf 8781541999571487998020) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 83418980840616371656237074) (lf 107214464221236) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104730989123072213014) (lf 139646433362016) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 138553096568988) (lf 6936642382528994508814) (lf 138553096568988) (lf 138553096568988)) (lf 141304157634752)) (node (node (lf 103914386186389) (lf 139651063988320) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399599773) (lf 882803944261713956) (lf 103916399599773) (lf 103916399599773)) (node (lf 7449976939) (lf 107762072190996) (lf 7449976939) (lf 7449976939)) (lf 3359031)) (node (node (lf 8412490009117514285188) (lf 9371783744745506291740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 954873085387358340) (lf 5682263782215928414216) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2023651) (lf 122056797306916) (lf 2023651) (lf 2023651)) (lf 3252619)))) (node (node (node (node (lf 548871) (lf 3309953) (lf 548871) (lf 548871)) (node (lf 10920724715757726105608) (lf 1134992876326617116) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490495625) (lf 7231862342004387381256) (lf 13490495625) (lf 13490495625)) (node (lf 16712114389) (lf 1062957271447273514) (lf 16712114389) (lf 16712114389))) (node (node (lf 92919001325703) (lf 1035935127954047016) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450033) (lf 1135001672419639340) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 882795691481792524) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711704186634616894) (lf 130857722298476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 5838725143) (lf 105562445185088) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 9127223304) (lf 3825541145) (lf 3825541145)) (node (lf 1144036915530023070) (lf 7305793436785970806798) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293453)) (node (node (lf 999903581552459926) (lf 702645111196188696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 882808893070671932) (lf 8523341883) (lf 8523341883)) (node (lf 139104127590573) (lf 10335109146) (lf 139104127590573) (lf 139104127590573)) (lf 3227975))) (node (node (node (lf 1597579) (lf 107212585173016) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 774706004842872862) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794187) (lf 8191147077034557440008) (lf 1794187) (lf 1794187)) (node (lf 2039929) (lf 7305793455477668479024) (lf 2039929) (lf 2039929))) (node (node (lf 9961448981879698046982) (lf 107213927219244) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953460909) (lf 1144013269855109172) (lf 12953460909) (lf 12953460909)) (node (lf 16711852233) (lf 999895880608120844) (lf 16711852233) (lf 16711852233)) (lf 70927023841377)) (node (node (lf 828746454143238280) (lf 1144024265844047944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 67623924883483) (lf 2023436) (lf 67623924883483) (lf 67623924883483)) (node (lf 64328745918533) (lf 6936669407425293664276) (lf 64328745918533) (lf 64328745918533)) (lf 3277083)) (node (node (lf 1297089473536049180) (lf 711654509474201628) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362575929) (lf 14899634270) (lf 4362575929) (lf 4362575929)) (node (lf 131407411994799) (lf 9445615755937240875034) (lf 131407411994799) (lf 131407411994799)) (lf 3211615))) (node (node (node (lf 10000343173) (lf 878307490923020316) (lf 10000343173) (lf 10000343173)) (node (lf 33538124849165) (lf 7084324435803647606824) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893165199) (lf 122054918258696) (lf 13893165199) (lf 13893165199)) (node (lf 17114816747) (lf 107764756545596) (lf 17114816747) (lf 17114816747))) (node (node (lf 1812127763) (lf 95666840666158) (lf 1812127763) (lf 1812127763)) (node (lf 93091568007182266614972436) (lf 1144019866924875840) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 2056411) (lf 13288128524) (lf 2056411) (lf 2056411)) (lf 70926620958785)) (node (node (lf 8043618172539877081226) (lf 1144031962425442390) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064438813) (lf 84665818234906) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099004218327990436) (lf 1062930883167993876) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309867)) (node (node (lf 88255274414894044026257412) (lf 774704905331245084) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 891787497707765768) (lf 1614019) (lf 1614019)) (node (lf 1007733) (lf 7231916400593078714404) (lf 1007733) (lf 1007733)) (lf 3309933))) (node (node (node (lf 11208302727) (lf 963877533244899358) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060971) (lf 783720900679024684) (lf 61026184060971) (lf 61026184060971)) (node (lf 1531287650685304852) (lf 882786895388639244) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139105067180221) (lf 129755526299716) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99516071190675) (lf 1144013270727770164) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515671) (lf 1135043453861691504) (lf 1515671) (lf 1515671)) (node (lf 69825498701915) (lf 6493947546356924235790) (lf 69825498701915) (lf 69825498701915)) (lf 3252619)) (node (node (lf 103364630364308) (lf 1135032463510175844) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115557138589) (lf 12013830180) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449960491) (lf 108861583835156) (lf 7449960491) (lf 7449960491)) (lf 3506487)) (node (node (lf 2751782947) (lf 8412580074508629049372) (lf 2751782947) (lf 2751782947)) (node (lf 56630687899719) (lf 6936642379230459625480) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056403) (lf 140748495257636) (lf 2056403) (lf 2056403)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702708119928856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 9298185919634883772444) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 8707601867903835865096) (lf 745551) (lf 745551)) (node (lf 16980549813) (lf 13288128554) (lf 16980549813) (lf 16980549813))) (node (node (lf 7379454317793297612932) (lf 1116999921246863400) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446953) (lf 9372062976718496792620) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134471) (lf 1062939679260966924) (lf 14430134471) (lf 14430134471)) (lf 141304358887615)) (node (node (lf 14429659287) (lf 105562445316160) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 1062947927477813256) (lf 12416622745) (lf 12416622745)) (node (lf 193522637217886) (lf 8781532962685419290638) (lf 193522637217886) (lf 193522637217886)) (lf 3244303)) (node (node (lf 2080612377) (lf 756688306724732952) (lf 2080612377) (lf 2080612377)) (node (lf 12953575599) (lf 12617441340) (lf 12953575599) (lf 12953575599)) (node (lf 1135037413930598572) (lf 96767358402586) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260747))) (node (node (node (lf 7158066364012550996100) (lf 1143997877564981272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 7084360459103108497438) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 7305757404690416893960) (lf 6375989319) (lf 6375989319)) (node (lf 1693423836756623416) (lf 8781532981377116962864) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 81605370723245044522893318) (lf 107213927350316) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 483379) (lf 9150449853951027707962) (lf 483379) (lf 483379)) (node (lf 136353804878024) (lf 882808885621522444) (lf 136353804878024) (lf 136353804878024)) (lf 70927023808577)) (node (node (lf 85232590831888008332066826) (lf 1117009265149542484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138001394393243) (lf 12013649934) (lf 138001394393243) (lf 138001394393243)) (node (lf 13134604253569890156580) (lf 8707556838504631844884) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244321)) (node (node (lf 6644129827) (lf 6346436651858344083484) (lf 6644129827) (lf 6644129827)) (node (lf 4362543153) (lf 15838666860) (lf 4362543153) (lf 4362543153)) (node (lf 1144045712696983758) (lf 122056126218266) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 107212853477404) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 864783493874843688) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695945) (lf 130851011411976) (lf 1695945) (lf 1695945)) (node (lf 16846119099) (lf 122058407919676) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 878304193998700596) (lf 14161240211) (lf 14161240211)) (node (lf 134702859460757) (lf 9298276011418640646208) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070875) (lf 14898937868) (lf 14967070875) (lf 14967070875)) (lf 141304359002361)) (node (node (lf 4093878299) (lf 126456924258400) (lf 4093878299) (lf 4093878299)) (node (lf 33538661785629) (lf 1112511164086730778) (lf 33538661785629) (lf 33538661785629)) (node (lf 13208400242012121219110) (lf 8191147083631627206676) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211569)) (node (node (lf 125906229436579) (lf 9150368772665060474908) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1071931485486940168) (lf 1613893) (lf 1613893)) (node (lf 1007667) (lf 8707655926492527198244) (lf 1007667) (lf 1007667)) (lf 3342703))) (node (node (node (lf 13355901063) (lf 1116979578335592478) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 9150422824656682041388) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916741) (lf 1062930883167813644) (lf 14295916741) (lf 14295916741)) (node (lf 141304224719037) (lf 9445795923012080205892) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99516071190661) (lf 963872584167505978) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466519) (lf 135798812934152) (lf 1466519) (lf 1466519)) (node (lf 53332689936415) (lf 90169483231246) (lf 53332689936415) (lf 53332689936415)) (lf 3514795)) (node (node (lf 6375596059) (lf 136348770959472) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472861) (lf 107764152565802) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040943843) (lf 8781650059574266019860) (lf 16040943843) (lf 16040943843)) (lf 3195197)) (node (node (lf 11342766243) (lf 8412616103305648078876) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821732469624815622) (lf 81372987424776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224480056518695862450) (lf 999895880608120874) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 954846693215076376) (lf 1335429) (lf 1335429)) (node (lf 828759099802157192) (lf 9298275991627431346204) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12175328519692063621130) (lf 882780298319052808) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 991351) (lf 1062971565098647594) (lf 991351) (lf 991351))) (node (node (lf 352267) (lf 878297596391964716) (lf 352267) (lf 352267)) (node (lf 11216124835161333661736) (lf 1144009971320225838) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122609976533143) (lf 108856349114380) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099734106334)) (node (node (lf 14429642887) (lf 1135012668542779456) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 98415820259340) (lf 16711688377) (lf 16711688377)) (node (lf 6778806307) (lf 8707863079980758712334) (lf 6778806307) (lf 6778806307)) (lf 3391763)) (node (node (lf 6509813785) (lf 864774697781821464) (lf 6509813785) (lf 6509813785)) (node (lf 12819325087) (lf 1062957276212330564) (lf 12819325087) (lf 12819325087)) (node (lf 62129856897071) (lf 103364428267546) (lf 62129856897071) (lf 62129856897071)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 878294296783290396) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 864777997390446622) (lf 59927477723179) (lf 59927477723179)) (node (lf 6375989263) (lf 8191237149027105013768) (lf 6375989263) (lf 6375989263)) (node (lf 8389615707) (lf 8781541988576371720240) (lf 8389615707) (lf 8389615707))) (node (node (lf 11879440521) (lf 1135014320024813612) (lf 11879440521) (lf 11879440521)) (node (lf 1532083) (lf 900825485033406528) (lf 1532083) (lf 1532083)) (node (lf 136353670561944) (lf 1071960072789655564) (lf 136353670561944) (lf 136353670561944)) (lf 70926889590897)) (node (node (lf 102815008792731) (lf 117660831187030) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 792714901700608020) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 125909316706469) (lf 6493992585651732906004) (lf 125909316706469) (lf 125909316706469)) (lf 3309861)) (node (node (lf 55528088969251) (lf 756690506821730332) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194305118384) (lf 17181335680) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1144045712428351662) (lf 130852219371546) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3359079))) (node (node (node (lf 2617319431) (lf 1116978478823964700) (lf 2617319431) (lf 2617319431)) (node (lf 103365905588388) (lf 92366493712424) (lf 103365905588388) (lf 103365905588388)) (node (lf 5704933395) (lf 882783596853706764) (lf 5704933395) (lf 5704933395)) (node (lf 70926889492541) (lf 140750105870396) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 29139004497941) (lf 107214464090164) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 117655261151318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980287645) (lf 15838576652) (lf 16980287645) (lf 16980287645)) (lf 141304291885304)) (node (node (lf 1946329101) (lf 136352529055840) (lf 1946329101) (lf 1946329101)) (node (lf 95509714816837451367415836) (lf 16577151002) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1108016365720846502) (lf 7231970434992514236436) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424565)) (node (node (lf 125906229502117) (lf 9150395794262824747036) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 8190993954647226564616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007267) (lf 8707709969688055742500) (lf 2007267) (lf 2007267)) (lf 3391859))) (node (node (node (lf 22541666164743) (lf 878300894658461736) (lf 22541666164743) (lf 22541666164743)) (node (lf 91277957943850287122137102) (lf 9150449846254446313516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1745045) (lf 882790193923571724) (lf 1745045) (lf 1745045)) (node (lf 16980549869) (lf 8781650087062056714310) (lf 16980549869) (lf 16980549869))) (node (node (lf 7822122132367603810436) (lf 102263910432826) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023591) (lf 98415417835528) (lf 2023591) (lf 2023591)) (node (lf 69825364451359) (lf 9529802766) (lf 69825364451359) (lf 69825364451359)) (lf 3211529)) (node (node (lf 6375596047) (lf 139647305891952) (lf 6375596047) (lf 6375596047)) (node (lf 9298023808194401697964) (lf 2023466) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129722662957) (lf 6493992588950267789338) (lf 62129722662957) (lf 62129722662957)) (lf 3547567)) (node (node (lf 15503515811) (lf 9371900838335818137628) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 693629112224530440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121131061) (lf 882808885621522474) (lf 8121131061) (lf 8121131061)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 1026906483659112476) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 84671522357256) (lf 13490512009) (lf 13490512009)) (node (lf 7852433461) (lf 891820483057057834) (lf 7852433461) (lf 7852433461))) (node (node (lf 9740205152083657170950) (lf 92368305651752) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071953480082833550) (lf 1026915279752134700) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295802005) (lf 1071941381091704844) (lf 14295802005) (lf 14295802005)) (node (lf 2089087) (lf 130856782774366) (lf 2089087) (lf 2089087))) (node (node (lf 1677910035) (lf 954868683447631936) (lf 1677910035) (lf 1677910035)) (node (lf 3825639449) (lf 1112496869227397128) (lf 3825639449) (lf 3825639449)) (node (lf 1144036915530088654) (lf 7231970431693979353102) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3195149)) (node (node (lf 122608365592719) (lf 1144050657881211000) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 891809487940640816) (lf 4362592303) (lf 4362592303)) (node (lf 139104127639781) (lf 846761396367867930) (lf 139104127639781) (lf 139104127639781)) (lf 3342661))) (node (node (node (lf 1597575) (lf 1035911486507892760) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 6420241643651337650206) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794243) (lf 1152996279987814408) (lf 1794243) (lf 1794243)) (node (lf 2089207) (lf 1153052355081388074) (lf 2089207) (lf 2089207))) (node (node (lf 1206988891270258698) (lf 864785695783780396) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12953460911) (lf 9150449850652492824628) (lf 12953460911) (lf 12953460911)) (node (lf 16711868617) (lf 140746078633996) (lf 16711868617) (lf 16711868617)) (lf 2105473)) (node (node (lf 3825410057) (lf 1035937874786959432) (lf 3825410057) (lf 3825410057)) (node (lf 33539064422427) (lf 108863664209932) (lf 33539064422427) (lf 33539064422427)) (node (lf 8634112179769926238370) (lf 6051225691885624573972) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162395)) (node (node (lf 6510092313) (lf 7084261378811794538524) (lf 6510092313) (lf 6510092313)) (node (lf 1581121) (lf 13288128563) (lf 1581121) (lf 1581121)) (node (lf 110621361578709332567834670) (lf 107762474844186) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3473751))) (node (node (node (lf 2483200005) (lf 810733704162213916) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350157) (lf 86868935573534) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695887) (lf 108860778528776) (lf 1695887) (lf 1695887)) (node (lf 16980599019) (lf 130853695766576) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 963865987097739310) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 105560633245760) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586587) (lf 1071964470836232204) (lf 6107586587) (lf 6107586587)) (lf 70926889394241)) (node (node (lf 8043492070650799079562) (lf 1117010364661170262) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 9933086740) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008066820260036) (lf 882786895388819476) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162411)) (node (node (lf 88253503491431971867082756) (lf 7379472334386467536924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620096901296) (lf 74769609359368) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 70926084186161) (lf 891802890870800420) (lf 70926084186161) (lf 70926084186161)) (lf 3178861))) (node (node (node (lf 4765048839) (lf 878307491057238046) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877965025444) (lf 9372080988917983051816) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1744981) (lf 81366679191564) (lf 1744981) (lf 1744981)) (node (lf 17249050875) (lf 122058944790596) (lf 17249050875) (lf 17249050875))) (node (node (lf 83418980840616371454885892) (lf 1116991672963498036) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 1135043453861691488) (lf 1515699) (lf 1515699)) (node (lf 16913170588) (lf 7231790287708884205582) (lf 16913170588) (lf 16913170588)) (lf 3162371)) (node (node (lf 10537361557) (lf 125357412712548) (lf 10537361557) (lf 10537361557)) (node (lf 139100906021037) (lf 891802890870874148) (lf 139100906021037) (lf 139100906021037)) (node (lf 8255283307) (lf 8707745989688981749780) (lf 8255283307) (lf 8255283307)) (lf 3408183)) (node (node (lf 8412526037914533249156) (lf 7379562406379015110684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 6051198663690790535176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023635) (lf 8781650068370359042084) (lf 2023635) (lf 2023635)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 711652313336627224) (lf 286739) (lf 286739)) (node (lf 10920724719606218145800) (lf 1144000075715575836) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490495625) (lf 7305649318299359805448) (lf 13490495625) (lf 13490495625)) (node (lf 16712114357) (lf 1071964470836232234) (lf 16712114357) (lf 16712114357))) (node (node (lf 11342651529) (lf 92368305782824) (lf 11342651529) (lf 11342651529)) (node (lf 35737416622121) (lf 1144008871808598060) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 891802890870751244) (lf 52232641372183) (lf 52232641372183)) (node (lf 115457138711701987074490430) (lf 140753327095916) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 84023517438318590189256710) (lf 107215269396544) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639529) (lf 12013600776) (lf 8120639529) (lf 8120639529)) (node (lf 1144036915261587614) (lf 8191237152325639897102) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3326221)) (node (node (lf 999903581552459918) (lf 7084261376612771282968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 1112496872717058108) (lf 4228243487) (lf 4228243487)) (node (lf 138554371817700) (lf 1062934181702877210) (lf 138554371817700) (lf 138554371817700)) (lf 3342663))) (node (node (node (lf 1335443) (lf 1116976279800709144) (lf 1335443) (lf 1335443)) (node (lf 33538393350187) (lf 9371720695450234617886) (lf 33538393350187) (lf 33538393350187)) (node (lf 1925259) (lf 96766150443016) (lf 1925259) (lf 1925259)) (node (lf 1693423836756623476) (lf 8191237171017337569328) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 9961593097067773902854) (lf 1026927928967725100) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953460905) (lf 1144013269855240244) (lf 12953460905) (lf 12953460905)) (node (lf 14295834777) (lf 11811553292) (lf 14295834777) (lf 14295834777)) (lf 70927023841345)) (node (node (lf 1269787) (lf 116557561462868) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 882803942785318926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 59930162274341) (lf 7231817312605183361044) (lf 59930162274341) (lf 59930162274341)) (lf 3293467)) (node (node (lf 1297089473536032792) (lf 711654510547943452) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362575921) (lf 16577708126) (lf 4362575921) (lf 4362575921)) (node (lf 140203773485231) (lf 8191246166121964421146) (lf 140203773485231) (lf 140203773485231)) (lf 3277151))) (node (node (node (lf 11074084997) (lf 954848892238331932) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723173) (lf 774711501327269928) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040845519) (lf 8707863076682223829000) (lf 16040845519) (lf 16040845519)) (node (lf 17114816731) (lf 8707746011679214305340) (lf 17114816731) (lf 17114816731))) (node (node (lf 82814444134824463330082835) (lf 107214061568046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 1116998268758130752) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794203) (lf 1062958370958917644) (lf 1794203) (lf 1794203)) (lf 70926084087873)) (node (node (lf 1286173) (lf 1144031966183538774) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 98416625795098) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074083391570215076) (lf 1071938082556952596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326251)) (node (node (lf 88255274414894044227608580) (lf 9150359765465805717532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630403) (lf 999873890375270408) (lf 1630403) (lf 1630403)) (node (lf 958563) (lf 7305703376888051138596) (lf 958563) (lf 958563)) (lf 3342701))) (node (node (node (lf 13355786375) (lf 86870747512862) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 810742497369554988) (lf 26941189316623) (lf 26941189316623)) (node (lf 1745107) (lf 891794094777597964) (lf 1745107) (lf 1745107)) (node (lf 16980598973) (lf 130855037943876) (lf 16980598973) (lf 16980598973))) (node (node (lf 99516339626131) (lf 1144021519816441908) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023609) (lf 1144050653250650224) (lf 2023609) (lf 2023609)) (node (lf 53332690034719) (lf 7231817309306648477710) (lf 53332690034719) (lf 53332690034719)) (lf 3318163)) (node (node (lf 1302559) (lf 126456924340326) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 11006828580) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040960235) (lf 8707754996888236507156) (lf 16040960235) (lf 16040960235)) (lf 3522871)) (node (node (lf 3154452519) (lf 864776897878818844) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768226848834) (lf 7231790284410349322248) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2056371) (lf 846773490995822634) (lf 2056371) (lf 2056371)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 810731505138958360) (lf 1106053) (lf 1106053)) (node (lf 828759099802173604) (lf 9150620974244193681436) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876623) (lf 8781388844198808289288) (lf 876623) (lf 876623)) (node (lf 16443547861) (lf 1062958370958917674) (lf 16443547861) (lf 16443547861))) (node (node (lf 106507) (lf 1134999474403246120) (lf 106507) (lf 106507)) (node (lf 11215908654132681343016) (lf 864786792409727022) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038151) (lf 96760244813836) (lf 14967038151) (lf 14967038151)) (lf 141304358756543)) (node (node (lf 10671546515) (lf 107215269527616) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 1112518859460280328) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 9445615749340171108366) (lf 1859683) (lf 1859683)) (lf 3260687)) (node (node (lf 4362330141) (lf 774702705234247704) (lf 4362330141) (lf 4362330141)) (node (lf 12953575583) (lf 1112511166905303108) (lf 12953575583) (lf 12953575583)) (node (lf 138554371768492) (lf 8707655920994969059354) (lf 138554371768492) (lf 138554371768492)) (lf 3293515))) (node (node (node (lf 1089541) (lf 1144021517937393688) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 7084387480700872769566) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 103363220307976) (lf 7449731143) (lf 7449731143)) (node (lf 16712114361) (lf 8191246178216592326704) (lf 16712114361) (lf 16712114361))) (node (node (lf 10671480967) (lf 1116987274916986924) (lf 10671480967) (lf 10671480967)) (node (lf 417827) (lf 963872582355566650) (lf 417827) (lf 417827)) (node (lf 117661972889752) (lf 891816085010481164) (lf 117661972889752) (lf 117661972889752)) (lf 70927023743073)) (node (node (lf 85232590957989897477251082) (lf 1135023667417153620) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855787295844221082) (lf 9530433550) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13134604257418382180388) (lf 8781343814799604269076) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3277089)) (node (node (lf 11208532131) (lf 6862945485923151052828) (lf 11208532131) (lf 11208532131)) (node (lf 8657575985) (lf 15972810803) (lf 8657575985) (lf 8657575985)) (node (lf 1144045712696983726) (lf 8707863086577828479002) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 1035935127148740636) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 9298023796645367906344) (lf 130304007577765) (lf 130304007577765)) (node (lf 1687752) (lf 140746616209416) (lf 1687752) (lf 1687752)) (node (lf 9372081034554964132026) (lf 8707863105269526151228) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7748434236364146507923) (lf 864790093830291508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 9372062987713613070400) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569883) (lf 1062971565098647564) (lf 14698569883) (lf 14698569883)) (lf 141304359002305)) (node (node (lf 15944730714125) (lf 9329049696) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810925) (lf 10335182874) (lf 68723570810925) (lf 68723570810925)) (node (lf 13208400238163494748198) (lf 96766955749396) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309873)) (node (node (lf 99517413531813) (lf 9371729701549977747484) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 1152996279987568648) (lf 55531042054213) (lf 55531042054213)) (node (lf 111830139851395718072385586) (lf 7231970443788607258660) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 1144021518340046878) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743823) (lf 864785692898099244) (lf 34637770743823) (lf 34637770743823)) (node (lf 14295916693) (lf 1071938082556772364) (lf 14295916693) (lf 14295916693)) (node (lf 17249050861) (lf 9445804930211334963268) (lf 17249050861) (lf 17249050861))) (node (node (lf 117110136316053) (lf 102263910301754) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 806225706286743560) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 8707601871202370748430) (lf 69825498701855) (lf 69825498701855)) (lf 3547567)) (node (node (lf 2080563215) (lf 136352529055856) (lf 2080563215) (lf 2080563215)) (node (lf 139100905971885) (lf 108856349188138) (lf 139100905971885) (lf 139100905971885)) (node (lf 16846282987) (lf 129752305074196) (lf 16846282987) (lf 16846282987)) (lf 3277117)) (node (node (lf 11745435815) (lf 954848889352650780) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093634) (lf 8707529810309797806088) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2007157) (lf 11811553322) (lf 2007157) (lf 2007157)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 963853892469833752) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 9372062967922403770396) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695939) (lf 891787497708011528) (lf 1695939) (lf 1695939)) (node (lf 1040503) (lf 1071978764487606314) (lf 1040503) (lf 1040503))) (node (node (lf 1171595) (lf 878300894926897196) (lf 1171595) (lf 1171595)) (node (lf 106114751783085) (lf 1144009971320356910) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 122052099260428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099734106302)) (node (node (lf 1253401) (lf 1135014321366990912) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 98416222961676) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 129751902421006) (lf 15504023779) (lf 15504023779)) (lf 3195157)) (node (node (lf 6510092319) (lf 864774698855563288) (lf 6510092319) (lf 6510092319)) (node (lf 17114325179) (lf 1071964475467087940) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574767) (lf 8707709964190497603610) (lf 69826572574767) (lf 69826572574767)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 774704907143184412) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 9150449838557864919070) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731087) (lf 107761266884616) (lf 7449731087) (lf 7449731087)) (node (lf 8389615675) (lf 122057602613296) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171593) (lf 1144021519279570988) (lf 1171593) (lf 1171593)) (node (lf 1466531) (lf 954868680561950784) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 891820483057057804) (lf 1794139) (lf 1794139)) (lf 70926889590881)) (node (node (lf 120409073885339) (lf 1035945571368353878) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004372998078618) (lf 891794094777851924) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134706081079493) (lf 7231862348601457147924) (lf 134706081079493) (lf 134706081079493)) (lf 3375401)) (node (node (lf 29140078370853) (lf 9150341751067296202780) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545776) (lf 17181892736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9372022478413690945710) (lf 140747824168986) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3408231))) (node (node (node (lf 4764803079) (lf 1116999920441557020) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877965025444) (lf 1116985074618466344) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430150867) (lf 891790796242665484) (lf 14430150867) (lf 14430150867)) (node (lf 14020102025499227619436) (lf 8191246189211708604484) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 46732801155093) (lf 1026927929504596020) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 126451354222688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16913219796) (lf 15972810764) (lf 16913219796) (lf 16913219796)) (lf 1157564759124410560)) (node (node (lf 4093878293) (lf 138547794247776) (lf 4093878293) (lf 4093878293)) (node (lf 95509714830349899516968988) (lf 1153057304628690970) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1108012517094375590) (lf 7305757411287486660628) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473717)) (node (node (lf 125906229436549) (lf 8412553052910864777244) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910645915652) (lf 78074452492296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2007251) (lf 107763145932836) (lf 2007251) (lf 2007251)) (lf 3424627))) (node (node (node (lf 40134926082057) (lf 878304193193394216) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458762415) (lf 9298023798844391161900) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443416773) (lf 891797393312530444) (lf 16443416773) (lf 16443416773)) (node (lf 139104664527037) (lf 129755660517446) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7822230220957885309074) (lf 107214866874426) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023575) (lf 846751500763291656) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 1062927584633110542) (lf 69825364418591) (lf 69825364418591)) (lf 3227913)) (node (node (lf 6375858207) (lf 139651063988336) (lf 6375858207) (lf 6375858207)) (node (lf 9298010295745849426076) (lf 140746079264810) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930605) (lf 90170288537626) (lf 68727060930605) (lf 68727060930605)) (lf 3178821)) (node (node (lf 11745419399) (lf 963856088607408156) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 6936669400828223897608) (lf 1646665) (lf 1646665)) (node (lf 8389566565) (lf 891816085010481194) (lf 8389566565) (lf 8389566565)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p23247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68c0cc81a5105e21d448c8113072e06220c5c18b05f2063a2a8c7070fe61cca28bc3a50a2d14162a8807f0f86217428287a08aa301fc3e1885d01e620bc0b5895b0c6e256c18883c1072e15423e1c14f0a0a1e9e21684e08f4310b4050816d06f2137a37cc393066d18de0d389188aa3067443a45178142027c08d8eda8a0b01fc4ba895b0c360aec3618edd13020c441b7847d05b901fe03f819311b618942828639063a235c36788e28a0b182447486c311c50c8e3d383038fb21f0a0c9c6250c1e0c5c31c407f8c4a01fc2a8863880ff2204161807f0916189421684250142027c014801905d20bb418e86370646141425681010326241c486881b01be145c49088190605145e245842d084a1a1c27885071ae1064e245802d005210b423280190586040417682e905ce188c40e810b034e24bc22c860701be145c2f5819311ee192c658895f0d5e258a0c9c607060a0acc31180a1013e0d0c1658ce91a661d6437c87a101e213a40c0819310dd145e18282b301420cfc2fa88f70a2e0d0c1658d4b1a661d6419687db8df21f6c2eb481d885a1094050809f1062208c35d88351033191476f86a08ecb147c2af4505884a115a1c2c7f90eb50a2e32886a085131be43b282e480ff18942a8863906460c7403f84a7051101fe31285510c7201fc191831d1102008400c80950516189431c8317064600a400c81010a0a236c4978823070a2492282c6250c720c8c25b8317063a0bb417480a1013e0c0c28288d7102e1aec08488ed1db6218a282c0190052189431c83170646040418e8505120e206c482838581be0e12282c0190052189431c83170646040417682e90142027c35d8505021220644358edb1271141635d832305d2189441a86450d421414407c19f101d1ef640087bc9033042406f8819070a24b240cc6450d4214141c288688b63183426f45518c1a1824181c42d09bd01fe18e832300fe0a2e25182899212207c0d3893a80ff0a24191831d00fe207448381a7125d0a2618b8323063a205c46b81a711b501fe0148019062e0c8c080807f104a037c5a3407f863a0bac1748881013e206403f890910e60c0c0f788c7051616c44a186b9129901fe440882501be00a400c83170646040418e8021094e02542a8801900420c8c25380951102206441280df00520c5c08082ed05d60ba431284250142027c01682890bd6157c7648193034e249403f886e903320640148019062e0c8c08082ed05d2028404f88930326209a144c8250512069c4b186b912ad0a2617482e701420cfc00c80210646129c04a83170c6e1894440802b0d3e1a842d884930bea147c0f382890d9e23f446681ef06052096191831d1036208c367882a903300a400c83170646040418e82e905ce02840f8882506062064439c2e905ce028447a833f0ca2192c4a686af1291209e0108019104e24fc43980df094e0254493807f80fe2542449c02900320c5c19181010042224c413893f01be129c04a8385124d224e0148019062e0c8c080831d05d20b9c05081f1104a0c0c479881991262064418864b067d224e06f889291e70bb417482e7085a1094050809f11ea0cfc32881890a21224e19182e905ce02840108019094e02541c2892511e61aec19f865112592096191831d00420064484881b094e037c04a8551920a0e1603f8bf48607181c15983230c6e0c74181802d00320e141a182e50eca1be43ac82cb0592037c0dd81bf0386207c40a8825094e0f94418858d0aa1220644088929d63116475880f09103223c44386250d9e1b0c4408897063a3b8e30486388f671ecc3ebc7d90fad3b862f78300822310b421280a1013e00b4015802100321424088818897b3186416f49518142027c5ec8bf303022f92144c019005a0f9c411892f12a2236c49283d703860a2276fc1890a113b7648c86cf12b53b6e28281929d370af474d4cb1857a189c32885f485b70aec16d42df85760b7a418c82310621b1c40d4c8b8252025211ccc8b047237e41288c96847308dc11c8cb09db3094c6f7432f856a0cba74dc6511d35322e6ea8c8b1b8708fc6e14ed78f7a200439f4c0d8c8a1a7a144c07f18190a1e14382f705113b5626781469da70af419c85e306010b6615d82d89da30af4325833c9d9f0af419b454b8c5207f4292855c878f152c2ee855087870f1c17483c29d9b2b3457286cb15d13b2e30b8546863f0c7c10d4ec9892e0fe23c1c7e50f053b1e17b83be87f70f3c1fd421d930a256c35d891884330864175821c8223044c0888509085a00d2762c2991d871c1c3f987548447027411147478fe21d1a376c0a50e121bb43c183da9d830f2429783da8e9b0f24297804b07b51bbe377874c9d7f15bc21847858f0a1cf63d8873c9d7b15bc2c847498fe61d2275dc27301613ae60588ea19d421d2275bc4d508613a760218e9d014b025c0524eb580960824200805f01093ace2b6826d044502c604c80b09d63175c3d187f90fb91e263f887889d5f170c2c14ead8ad2160a755c8010ec93aa63a387f10e093a9e03180b09d4b1c14388c7f10e211c9e3f887269d471ca4750c7f30e253a7e3e687b10e193a760e587090e771f9439d40f188b21242075c0eb01e200d274dc39f067d3a661cf865106753a5e22980ba9d2b07ec2ae4115893e045425e4e938a321552317c61d0c5d) (q (ReplayFast.packedGroup 6 0x24b615e833a924f0bb41de49258bea24041e9843092430ebc14d44138802104a3e0c7ed0f811f763ee85d6923b03440814919804a079220cc419014d243623384e48e3f098c53b40898fe61c7a043c0890002021a3aec2f90779104e02284190826138c26f814f08ce1d7405449098e161cdc0d74907887639e2390c7e50e411e963f687a486730af419c4905886224062bb85750be923f6018843091ef047c07e48f58d361432479c64b067123b621888e987a617d2473c32706b51dd63f9877491c70c641df42cf859e040241fc419082a20fa46dc3cd081a21ba3bbc7d10eed235e1248247199d1c3e3bd870e919b11e427047378fa21cda463c755053522ee26486930a1922de05080d11da922ce1db829a9157034426a8146914f00e405245118c56189c28848978c56189c283489385e617cc2ae488f80720212396c15310d6032c41546758fa21cb2334c6690cea17d2443c8750149220624080fc90eb3a7c2c248738412071a3abc7b10ead1d96022876490df015424383e490d7025c020815d01451f360f88e928a1f1ec43e6450b8a1e10842854869884610ac284428b8c4e0e7c14546a18c4e1a82432c051081e0fa2431c3210435206e15d80f3062a0b7219bc2bd066d20460d88e9c8f331e6420e4337873a0cda37fc7e50dfd203e23384de8f931fcc3e440198d4e00623d0c80f0f422432407c811101e206a408c1a710211096212809f1003115c20880c486630ad419847ff90021ffa425c4c5030204d2423c2f9078920fe0658134906b18d405248318e261e063f98780905704d4413c7270e091d96051875d87b218d6387877b0f0d0a8e3c687e50e2907de30e8634831f07ec2af40dd98da054c697407f98ee054c69b402b843a0b2a00cc07f0032198c0c7401981ba01fc18c80190c220d8c0fb897500561d720fbc07f06320064308836301ba00ac3ae8826805718442178425013e00b401086270c8a0e643508c0d005616e40fd851f0eca3b2420186830a8d00ae0fb82a30505006606e807f06e600641b7802b03d20c6441582af042d20be3128ee2905710bc21282f705fa07dc0fd85b9181a1d747718975104f261435b895a90470bdc1e24305856617f41824815892e14223d0c7a110451fee23785f4860b1874184830481bb01fc06e86638c4a0c847714603874616e20c7c60312ae063c4ba46039dba198c364890c81bb01fc3fd80dd12b61adc301898481bb01fc3ae86630d92037448647fb80fe255c4ba86cd0eba037448a46638d961b344ab463985ee0ba410d460392ea037476e45058c4a0c8431c43638c4a18e206ec31907320abc1df407f80fe0374301850481bb01fc28286b30d92198c06e831b111e25f41cc83c106820dcc1b783631165141633180dd00fe221c40a87fb06360e641e0834106e60dbc28288aa902b205403f476384160b94755873e8cc7198c03f46f78dee1d8a165c2b30595209631386450d39207e23687e90f3b1fe43ce481d85760dbc188861505b9205e31487648e871f643a14815921a1b2c4ab47eb8fda1faa331c66312ae1afc4bc46638d7a1b244af436386c6236c36488e28a2f374c6ed82471925037603f862d085a00a400c80dd09c212e4331816b0202145c18883c107321d763ae87fb92c61ac44ab45178ff620543fd8823121a258c28b87a1833621ba3aec6c90d6625f2331c07f01ba10b426f84e101421d740b6837506f6198a3aec07f0c5a037425c842d09be1384050816d0f420d041ba87fb0eba2056366881b1242145c408c19d10c9037603f847d08f603723fdc6b30d6a24323aec505110d1be605082bd0df11d6e32286848de71d0c3ec87ee8c6f09742c681e682230aec18882dc81bb10b4050811102da138c768863701ba1b2441581a310b10376050816d11b6208c42988f701ba0d2463586f182a634b231bc0a102da0aec16e83110c6d180e364818f8d9a2452088c11109ba063c4088887034620ea0c7c3410c3a0c3c0c786f30c06236c4118853056617f406e82cb0eb61bc43f486328c071b343018373107e068c40a46f386de0ddc331c8a70d9a22aa0c7c18f06de18de31b8823121a068442946378d9a180e40d81a31095063e1a0818f0a0b0d8c46d418f86c6205c0d1884682230d0421684e3031e0dc4088860306da1412301c8870d7e225a282c36311b61afc4744363861e187415985fd037e0c1631982c9043b0e143f4418f831e257c360890c831f1afc366891c822322ac35f88ba80ff02840158019110201fc28288e705660c140c7811112b6087423e84dd08f205b44c083410c061b1c48c837106c622dc0f08901037e18fc164875d0de61fec33185790b020f1c4b4421d92b620bc21680a10052006408084df02da0dd431b4111831e10b4050821d022205b437ac47d09bd044610e807f0a0a239c4c08881085a00ac00c86f5116e07840df895b09be1ab436384a5130a24641cc81110a26379237ac18f06e201fc10e898112321b1c4ad421d80fe063c050809f12b61bd41ba8919043a067c43a811310330e940c446f580fe063c4ad850511ce02840b68ed10256240437a834312320f041cc89750d6e261237ac07f0142063c440850511ce05b406c84dd126a181c18282b3084a0b2c3b086f50f3e11b422c89470f8712a422b418f80fe2174050809f12b6) (ReplayFast.packedGroup 6 0x1cb27afc31505b93ca679480a89ebb00bc06381e7058603827adc4771e493d6626484e09eaf059c068814a9eab10c40a5865306713d4e37e87071d251dce0ea80348baf1dcc2eb4f0d85d206324bcc175098a04d2167c15d1e1a3cd2095c12b059d1e463cf87908f4707c44bc87cc89231164248846d0f3a1e8a7a8c02503cd083e144873f041d3d3e75080b29e670f3c7994f4d8e6e1c5a645c04d19153d2621e8f48907f05cc41f80ae9e97032c0714f4982fa02ba7a3c0d101fb013423e812901f93d161e98f149e87124c2324f4180c610e40b981531e7f02bc75280a29e7b19f424484e49d6f15bc0508eb69e770e743be4f3980b6020a79bcf2901453cd6092808285470fcc15180ae9e6715bc5324f3184860292797cf271d2d3cb621e8181016507460e880349e570294794c63507b53c9e389870701493c962b98f238ae217d2790c1e103ca150416e4f1f87e609a42a985b89e3b08dc759c56d03623aca78dc70f0f313c664b185f50ae610c2440c05511013c1621e8f049293150c4a4498193020b72082c3f305463a5a07fc105003603fa1f0c5390a7e0f844b184e50b0e10c278bc4d70be93c562c78f138cfa2546335896312a217d2788c05303ca00bc07e4f0f87361df2786c95701453c2e2b782570b213c261218eb512ae229a783c7090dfe020a782c181015d3c0e38287111de13c067528e969dff19dc2c747e58e1a1c1437787110fc93bf600580b09df7010c0d880a91d521ed277ccef11def1c4c38380a69deb1c140544ef380ae150c1f546519d4a02a21cfc39f0ca21a92778c26b1d2d3bbe425841704453bb621f827910951c96211859086070c0c3924eeb9d52088a764c43f1d9111fe33a841c88e311c423f85f49dd31c140514ee78d26141a772c65506753b8e38880ae9dbf032c09a4edd8e2602ba76dc1b104453ade2278eb69daf125c1fb40138e9202642b4826b0ed6004c1114c6b98d60f6a76ac40107b13b46111874f0f313b2602d8eba9d871ee43df4eb384f2088a755c44d00e609a405d4ea7836e00d22a2c05507d514f629e85450be93a7606881469d2700e4051492f80aa121c1f548f5898a1f82479c05b015d22ee12588a69097016c058482b889a01cc05d480d8a1a202e328839f06711fe61398e968fef06043ee87f3801202ba3f8c56504e616aa05ac00b01691fb602d87050e2202c23f2c0b10016088a3b1c0390ec51f8e15e892e8ecb025c3b2472d81361cb2376c0450dd9045631581148fc30104415406d879201b23efc44f11e91f7604d884a8f9b18843e647d988923b22110c09d0441089e04e82268fa3188474945578c42155a2aac6210aa90f661e483d8845302741144225813a08923dac09d1d650f761e483dc87bf0f241ef43db87920f6a199c2b506651246311849081e3188c07846318c3a18c2319c61d0c651a3630f868c8d1f187c347468b8c3e1a2a09dc09b027504ce04d81328273026c09c4137813604da1f7c3cb07dd0fd61e583f487e70f2c1f94135813604d2059c09901650b2615982c8859b0acc16640ad813202b205ac099016902be04c80ae87e30f2c1f840a3812e028a053c097014d02a604b80a88efb0af4479477b889e22ea3b9c77d0ee51d163be87448edb1fb43b647238fda1c8a3a7c77b0e9d1c6e3bd871a8ed71fcc3b540158fe6005239cc7f30e711ea63da87a88f3f1ed43cf47bb8fb21eea3dcc7f90fb9033e3fc80ce8f631fe43fb47ab8ff21ee23b8c7f90ee11e5e3d8880c8ef31ec43bc410f8fa2043a3cac7d110151ba63f286e88dd71f94375478d8fca1e323b3c7f10ecd1b9e3f886e68f271fc43d545d78fc6175a3c8c7e10bad1db63ef85d6883b1e5420e476b8f2610723b4c79708391d9e3c8841c85cb1db417247258ed60b92391c76905c91c763b382e4821f1c9408746e98e46043a067c71d019d005637480148dd71bac00a46e78dce005274cc0a1013e062a74bc43901323a9a1f3c05107cd21961e68864831f18a40c74c0d8c4e303274ac0a11da905260508148828b02840a2414b8142052a0a6c0a102990fde1e783f69c07027c74b40bb813e02ea34ec6270d390cfe15e833e867b0af419e46a58c4e1a9234fc6270d3d051e050814688cb0f4423246a38c4e1a8a06bc2c101ad0b7615d82dc8abf18a42af455b8c52156a449c6291d291576314855c8ac318a42b043fd879e0ff21fcc3cf07f1149e1e9852687c70f341f143eb879a0faa1f4c3cd07d10f9e1e683e6893f18ac24f45e98bd2224a437c3cd10dd34b623384e08f5f1f443d7482b812e055c065882b015131ae3c086fc94cb112c2184963899a258a40ac4491029261621084e08fa71ec43e943e580a20f3423c840f07c9260602981e480db0114128852f0dd901ae035806d0601223e2b285aa8ec7223c041830d0ec525f625f84de92f33b5c105497581061c0e3bd870292d3122c08f84b683d70f3423c805707c9078e02f888e803b07ac00e81e292c7132c2fa476f85ca1df43b747298fe61ca24afc02f0201256e1e683e49287092c4a149578dfa1c1e3f9870692a30f44218494d849608c47014949879a015c1f34947876e39724a1c233193122ae05088aa927f0af474c493b8c9e1a8249cca6514c21acc53349359d860a6a497c8f309c5249e1cb892703210cee15e839d0675))) (q (ReplayFast.packedGroup 6 0x17dc10a83551aee0fac64a4633954a071456243eb80a6257c0f44355851a29dc5378a8b150e0a9c157830714d6293c1a6c1ef03860d2610582c58de618ca10ac9a3133608541d9899c842b0c241e19009054e0abc1468997133226540df81ef1f3d00de0a7811f058a08540b38c75076606bc39987070c8e359c7fa83eb1a8600dc7ff4215842a0d5408f82c506920ecc0a7834d1212191a1a6c14f19ae32140d787310fee0304631434987660d3210ac11f058a05b44978cc5076608541e183491c6508560a782c5076606bc3998707014e028c115824d00723784620821500390d5608f82c5029e0ecc0d787330e621cd438387110dfe191c1a680c3018232145e98c63007e05cc02d88f3010610e41ff8ccf06a7125c25a434d87862a945648ac70d622b3449f8ab1068e1c7a1a4c2470e3d0b160a78d63125e059c7278cbb1b3e191c3858737035e06ac71581730182342a145cffd0c2a19f430986110ce61a0480c84e10992133c69a892f202a0a2c72b8d9f0a26207c0a98cba8517185430986110bb60b143ce828b07662a94804892d14de0d34550428b8bb617dc1a9834906aa1fa455f8ac515620f5c772828b157a28ec56684a920222b023f4d009125a29ca3cec6150c12176c3ce87e913b6069455349dba01224b4538834d15451fa61a9834906aa1fa4804892d14e91fa655a8ee5033228fa3cec6150bb61b3435986c90f3a0d243f48ad305162aca3f4c31b125a0e6455d479d8f3a0c6c1cc8aae8f3b2aa47c083a5033228d2162c6150c12207c16289dd0d92276a162c6130c22182416283b30c12176c2fb879d13e2402449689cf068e278a3cec309059a0e161c28fb0858b1e740e282c50fd20ffc1eb86cd13e627b23ceca130d922842162c2c50bee07143f486cd13ce12a43ce49e793ce40244e347e9939e40241d989f08f3b1b3436486330fd21e7450089d913d227ce80489c893b31164236481f8c2a184c30886090bee282c50389f713b20c241eb89f3095227fc22c881e9f631fa47d850159c9e39a46d490150766144c0ba89eb135a0e5c18d4f9f84163e7c1664d359ac60ecc26484cf1ae634d4289815502ea27ac4d68397031a0bb41e0501981fe35da715c3b71c5529961e78a64a02f04940d7501582c23312809c1530c8d404627f900f821a124240fc81f1f6127b64f389e907ae27b218dc31b078140361eb8e6ca01707040e1835e91fb23f40a54f51802e3d42804c2ad0785401e0298101005e079a802c4391f7d400e0c088f2a003058c0514fff849a02a27fec67d0ce63a3a7fdc6830d02151a7fcc16b01fd3fde1d286a29feb015c1f54ff384ae3eb27f8cff11c42094c7004ff1847e08ec72c4df98476091c76c8df8992b3fc464a823519453fc611d824d1b953b6611f8ed89bbb03dc6ee4fef808a02927f6c67b09cd3fae2978cc28fef1c9c388843d0fed3fa602d806317993cde0228f369fcf1e0c1ed4fe5823200d26eec61b05bd37566ee8e2b049a37526eec247048637727b6c5fd1ed93f8e022883507b13f8631486270b6930ae031805b18553f7e02d80849fbb056c0534fdb80a603ea376c3c90dd93a8e79687dd9d461f727ecc70501493f5e1e78f6f0fb201cc0624fd5888a115a771c05b1dc61c127e9c4051bc53f460608cf49f9f092c2e185849f9b05bc28447f38fe604d27bac09d1ee93f2e25183f89f93018c1f9483f82a220fa7e3c1530496029a7e2c26b1b913f0e34485009f83102c6ef487590ea02a27dfc06307e13ef611882209f771c3438c80a5000202ba7dcc569044d3ede6f485691b91192602f83f08c8f011405141f98bf218ba0fac6470c9210c2075c1f903ea03aa7dac017004a07a20bcc179024206aa7d9c26d04493ec62fe8632925b0e4c4964faf86f2206a7d6c56f0b253e0632286a09d8302640c084c51f0202ba3d1c7090e0e1e0c76087a307b53eae264844f08613ea6021825101491d063b887409f4f0e943524fa5884621a64348507074a1a7a7d1c1b303e6088a3d1c05f0dfa1e2c041808507e60c343d14fa18ade163a7a2c56f1e8a10c27cfc7430ebd14fe29f8e9c8a63082c29887ab8f561d027cec42b09c13cd601d8f349f3711bc23d8f249dcf113c7734f999dc61bea098c7490e0e025c2b4823f0ed6029c0528131000a089a791c5970b22191c7914f978dd61c22238c5730ae211c200ac0cb00293e560b980ae819f033c38e4811846e20427c9c05f059f00e41674f918cee137a7c7c1b103953e3622885089f1701040524f898e221d4a7c3c43d02fa02ca482c3cf12093e1601180949f0713540c84f818e361e62418c03f08721004479883107b522ae0c188aa9eef18647bb4f7f80160212635c401007e31aa3c2c785039503be01a80ef03d131ae75a852f18d53df628f85f49ef715a43b34f7980c610e405748f7807e0f64041846711ed3dde0ee82da9eeb15a43b54905889624127b9c27301653dc62b482229edf01bc1e784090fb13aee21f8eba9edb0c243184f6b84f23a5a7b4c4e309c2184c32385f49ecf119c1ec4f65819625e229fc39d029514e629c853f0be920fe01d805b1e6a1bf437d87290e2220fa76ec17311e5100e201895a802b026c1e5806302e6005476e4eaf8aca3aba7b1c70710d53d8626484e109c611ec23788ed8cd63c94476472d82ea) (q (ReplayFast.packedGroup 6 0x8ec052870d0dde1de41108279176e3fcc32c816106b922de3758b911dde011415a82b7116e2d9c5a58b610142133c11d8f33014a2edc386856d121122de022824d1dae02942948b790e1a3af47a546eb97223bbc02283c901320ae415b806308721b9c3758ea70e0a1c540a78163014a02bc5a1823b02de22dc5a64f4b8dde3c745db4f47814a2edc386856d0dde3cc276bc045049a3b5c0524f31856a0adc11d82269e3f059c7a34ef982260642777c2b9056a054c0b98647104e04ca715c0451c563aa43e14ee58b8616a2771cf3104863b5e386873d1c9d08a613c82289a87091c6a14ec38c32151a753c2b9056e01147cb86468c07180c2da4025809a0f3c05080d1004a00d274cc51f1125395e2048c8a91fb014c47e4e4f856e0acc02181cc9c570ad415b826b1f7918763ac861d0c8d37e61e487649bc30ae4159812501c137560b388b69b6f10341f34873856e0acc4394d43856a0acc0b08d429ae7133429c4d43875e0d6269ac4c909bd3476267816909c9342e221845687f311041fc4cd781da00d265dc05b1e9123de0b388f6992b1f6c3fa866091d30f444744c6382a23d92624c12502a23d2a61cc7690df5020604081cb8016072a5f0c52907c5050e0a18ee48f0b1e141ed4bd388023efa25bc405092e12da562c40b10dd16f621e80ae8b6f090c05442c98b7a108c2db421d859208747b645b381a20512284c3cf00ee3a9a24cc4990a1116be2d785b3086118fe31f8660958313cc18f461b8c3603dc7af46318bf20c3c31841f7861e07da53ac38d14e92afe1258cfe957b1c340524abb896203ea164c5fd05912ad61888ab38c2a0b6a558c0f302d92abe0508bc3178e0c9c5e443318c7e0cc231dc6af0c761a321cdc39b067d2aa67718e92954f1d1c39382250442106c0078138954b10fc7a78eb295471394294846707bd2a8633d84e2952f19043464a878072016c7a9808494f314a479b4a758c8213dc3464a738e0a1c4438686ef1ddd1e8674c87a094e30c5c16e4a6f862e183c16d476988721da23bbc7770e15044612b859281f3186c07c811094d709642c94a4f8d06164a51fc23f0151281e1188ef8940311f425b49f386e20f0a4f8c29906160a6a4f6c1b10f6927a60218f3093cf1a042fa49dd8992110c286429d8412090c14e40cd819a042409a49db887a400a4d1cf890531266e2fa890107a63eaa2dfc4290b7d265e2b68fb285b30c5416c499588923b5a4b4c4290069257e0308177015d24767cc808292333834662823b1c9d152e029847d05a2247200bc01712310096012854b07f51f5621b83f28e9f1d3c3ea492d8882101c03783fa92131bbc11348fd85a20782455c1651155238e13580b0903f150429d85f48aaf07c428c855682f705ec47947e98142136419a88fc8e3f10e438f47d9810625a41f847c3846202923b4c0630e221e2478f80b085a7079400e81b905a617d220ec09b0ad208f4193841d0ed219d43778139001e3ee23cec16101511d6602283d88e6b14642b38ec30fa11c7e3c4871100c63efc057848b1f991bce7d187d087e7017c1f946338496029230ec14f1a5917de41380a28bbf01cc1c2c3cf0fb10d4e2648f90863f0434078408f8882110c24f405d8306053201bc0370cfa184c308808f00ba0c7c1a980c1198a1154689431f81860d4c620405d811e00dc7fe867d0c261a0430485df0c3a01740618c3880bb17dc02e811f02be0ecc02480c301822f4c5f090010e0a1c2c38887371e9206a4627831f02de13241c2405d823e057c1d98049018603045e98be12002018c3858c490e6e01740d4817d189d17de2fb80c301822f8425e8063080a31222fbc049018603045e98be1200212e425e8705091610143c485f71891187633e8037011e030466e84551a3d17de21c83f088ab016c167408f8bbe182430983ff011e115a1c5c4c90892141a1aac2af11c50d360ad87f6806f19f466e86110c2619f401b834d1ace0d4e20583e2869b24bc736428b882204a425e405d880a0d4a01bc34d0516182434086110c2619f430a8ffd006e396426d86730cb217dc2ef805d0182047c0a786470e161cdc26d83b30a2606a40b7831f06aa0e163e1850886ab35cc68e816702e636da18fc455011f11042218115096901760a78e5907860ecc04780c5088e0172047c6470e1a1de40478355070901761d9814f0c8e1c2c39b811f035205bc28987090dfe011402e8d7317ee142424b8d6f01d7017c200808280bb031404f83b3029e191c3858737023e06a41e187090dfe1c343bc8757008a059c1aa83851bf20d6c1af82b5071618cc133811f0376017448d80eb063d017630e86c906120a741668c311b2e1d64040817100ba0a22319ca7d0d9229ea1c2c263003a37545264355840a098c00e8dd514f2402c6f4434d8516182434086110c2619f430a8ffd1cb2053c32387090dfe1c343bc8659097a104420283ff1cfe3cdc6bb8c530766078c8058de907d6401c1558262842b10dc1f840378cfa1a0472c86090d0219cc30886130cfa18547fe828b006e17dc10a83b3069a0f0c5528ac9060e0e1416681bb0c66099c53b434d8c121a0430886130cfa18547fe828b0ce600dc1d985f7042a0a341aa900905560a845528ac9158a295454b830706990d5630486810c22184c33e86151ffa0a2c33980370766) (ReplayFast.packedGroup 6 0x24723d1c0450f4540d6264871e90eb17042b2887499f308fc1298cf890eb19740b18874a067011444350318b823bba3d1c4390f4540be45389571e71378612a8de09e5714a479541098c4a189c37140af887e016c38287090e221bfc05780b10212020a816c43f1ee309e43f2c7e501493c5e78b814c9dfb029438687050dde1c4477e8f708d2b09fc34a82c8821304241c7902b84f61d8a77ac32702b62a9c77a50298e0e1e0430e47fb88f61fea813c15302ea06b2812c04509be138c233814f0c69408e30f86210b492d8e1688b629703059c5c050218aae0e242d347b189aa1ec280fc16b09cd407610282c300393fb60b58feca03710040f140db81b6020a80cc05f010504ae029812aa02b10d41ae501185760402459c5c71165400e2b584c30ecd4006267814c9ffb054c4bc4ff98c22153a7fac11b1fbb117c24f4ec59d8a18ca7e6c1291f313f26094847d0979055e6bb81571b753efe18883009f7b08c47104dc384a2370a6e5c2430462372a7d9c43b06b93ec631586270a153dee04e8f7a9f5f1b5c6064fa38c360b7430a84e69eff0e541df44bb8c4a12ea771c5c31dc5038e0af80e28f0b159421b87668e9b00fc3a6852f048a08243c387850e063dfa18fc7a9063d3e7e1cc86a28a4f020c042811f040a401a239c4730a4d3e6623e8eac9337199c339899a8de703c419186f29f2f194c19e4f8982ea13142804f6589be128c36e4f5f82aa3d5e193827c8a4f034c55e41b98372149a7a9c569046616127a7c3af1dc51d4e13687529e97124c7734f1b8ce6137a368c3b70d121b4277dc4590f222762777c5650b093b8e136822f05351ba6081802f03d1036e06d86e6891f1d247b8412185760afc0f340c985760afc2f085f30a8e079a032c0c900ca048424786e895e305940a549218492248208bc11715e13b7e0b584e08ea708bc3a94aff8ada2bfa755c29b02de3aaa756c2d11ff10a06140882a9c9f091428785691c9e08cc7564ed782a23b7a727c6ef0e7a3e3c1488eda8e5709b42d54081824a318c397872b0e7a1bfc0404e2b801e039a5dbc0d5120106b61db851303592e0626784e496f3057c0d74b738136131423f8c62883b055420e4753875e0554193829b154e1d4a5b4c68915a52d8e06881651fb52d86267814886bb026c1ae4b4d89aa3b5a5a5c52f048a160a57fc26d0b512bee1cb83bc95e30e740a0818c92132284270868112c5228627184e708f6258a439c4cf1ead203e1d981ac8ee7077c3b946f182c2057437847b18306380c011814c8eef10ac2c94635815218d41ec475184b21bae34185968cbf1a0c77d89808bef0e1462645d58b1e10ac26f45d1886e19221f5cc23047630da1aec4c50ecd0d6616883eb003a047c102808685c3049479a800901c109f62628175026d08a615d82bd06fd088616082bd029504ee7158447056208ac15c82b5056e01141e48097014a1c3438286ef0ef21c9c373805904522de45b082211212106c2b18269017e02ec0b7813b04fa1bac02f88a1176d09f615a822916f22d8420d82b10456011405287050e4e0ae41e48097056e1b9c02c84470e1a1bbc1108269017605bc09d80bf0e7a096c7a38afb10e62d2a114c045056e0ac411580a50e1a1de437782290baa0b8c17085d1056a0acc2bc835d0cbe088448485f704fa1d443d883588cbf03045b9435d8dde1cf411582b5056e096412d868316e62d8c1138e4f0ac614a42c7435982c20d741ac83b30cbd1bae6a18afe8bef03045c042b1808a0ac43bb8f1a85633b8c0228eef0a521a0c5c486eb1e8e17dc2a0853b101e028c38287090e4e1e0c1ef8467169a1a0c1588af112c6137a5a6c46705720ad44be8138901f3d1c4078b610ac6293a407c153169917de0228b4b02a617dc05181750e122da43c184c9101e0f7a7a3c6831e8705a426784e29ddf3c6c3418eee9e6303440b2805305a2040a777c5950ac63bba78bc4d91e2d3c6e7718b889df710ac27147778eee2e42777cb7916c30ad415b804504622d843e14777848e350c3bb80a49dc703047154ed9803e00cc0f045f785720ad402281530bee04ca76bc0d1029916862d08f1a9d83186416d4ea98c221532715c22916653786168801c8f0b012c3c24ddd887a3b0200ac4390029004e1198012954b09e45524bd384623bea3f8c5c30fe12e9e01d8de090e700f44394b8788722f4a10ec30904392dde264850c8f3b00e43ce4b6784a63f7231dc24b1db10e261c4863a96a310e47e44a97871a2a5a55ec4d11e852ad62288187074602ea07cc36d01f129ae1b78ab494cb0c546ee490d8c2a3eba3a5c60b0a09112e2118592845308a45bc8e2b171108a622582b5056e09643418a650ac610ac2b78bb70b2e14a43a5822916f11d2e022874b0dde1e0c38683df0c8e053c4864a65889626063418a6a92130ad415b856d044d1bae0228ee28897112c7158b788897112c375890917223bbc0228b5116e60284267823b1e663d1a484cb871c562dda45bc9810039112e022844b04561bac55e8b911dde1bbc45b8bb716f215b479848b78ade22865ab8ba70142133c532444b97223bbc15882b50dd622dc4848b67176e15bc2258ff31d7a3f8433e866b0a76258c79980a1169a0cf411d88a096cf011415a82b716f208ec2b680a516c33aa41134909808a0ad415b82b316ee)))) (q (q (ReplayFast.packedGroup 6 0x1a0c3a88fad0a5235e41ed8d4b0efe1c4477642559ac208ec6a5420780de101c1fc41bd818606f20f6c5290b2d06f60578ce9019e01145ef815d024a21ac79b87090a521bfc390808705c2070c67a82572039033e05780ad1a3e02b406780c318a5033e05684551aed01f602283c9014a3f8c38480cf1fcd00260e3800900fa0382067c605014a1c2437f8705012e033a06dc5970eee095427140cfa05e016c7ef830d01b606f40f640af818602ba04ac06f0812025428284bc815f02bc0228f2b04ea033c09d80af0ea2081c7df8359008a311c7a08c0686b3011405287090dfe1c143c487270e221c343778fe3205e09dc70a8e531b62058476e832702710c7e611810718a90b9622190348563384c7768e7c84ef01147ef830d00b610e45c383f31ef23a5c311810b03e20e3c1728f49063d04e620a84170272003c1134275819e02bc02280a51fc61c34382870908ce1de4393878307b614a467e8751040e34246788161064e3d5c68d8d350cb219dc1ad83b31a45081e4398dd5073a1d4419c877d0ae6163a0bdc42b09c9033e06180ce820f15b42fb40cf815e02b402283c9012e0a3406781bb17622ed468f8c53205e229c02d87050e123f8c37f87831c423f7c1ed830d0c0a07b43738a73020e09d40bd41ed83da1474298417b84ee1d8a067c0af01b202b402283c9012e2ec45da8d1f1bd2314c81788a700b6047c38287091fc61c4437f878308ce3f7c1ed830d040e06f4373845d020e3d240678e85087212dc73f40cf9dba05ec06740af81860eb41158359056202bc126823b0682011414684fb02c20fac5bd90391e6e388c2948f0a89f702bc11d8cfc875b02bc126823b1b910d6605783411fe102be05783591a120eb40618c36875b2e5411582b1008a0a341d68f37150e14a40e08ebd2072396a1d6c14f02a636744398dd5099e0e743f14359815e02b472c4329887a2472057c0c3015d09560a78a78815f08ac02283c9051a0eb4158832906b21d9479b80a308ce14a438287091d7a1bfc057905304a902be27d8045150e07045b780af1bd50d66115804507aa053c0a983590cb61e1c38185950a95196e1ed85290ea10d6611586830ea226043bb85711e7a1532194c22b008a0f245ef83290eca3cdc05184670a521c2437f8cfd046e0d6467a43298cb60ca21d6c0ad008a314c68f83ad040a3f7c54386fd029e054c3c08dbb07b2133c69643ad815a0eb45438f37038214a46f08de8875b08ac056814f11fa0eb238ec98508ad152e2a58c068cb7053c0a9854b19e1165602288fd040a3f7a27dcc13046e308a1d6cde9046e3882194ccf5046e33f20d7c6830b2906ae21f84c503023f0a056c0c3015905fe0be8f7882f3196c194835a80cf01bc72b406582f213bc27581a900ca0fc41d683a900cd05e60bc81ab035e13ec0bf83ad07e2019e033871c91ef0e642dd42259d4208923f0c15d02c233923d1c2c120211bce0b28e9c8bef0114816445b82de3de2056c0c1015a116c3798bde84ab09541688f311f6a301c7a087f7188e10142fb46f3808a02b405287050f121c4438686ef1fc61bb461185690de61e467df8c468de710e40318b51200a3dac4af8f490de5149e25f84cf180e05cc3f0445b847e02b4611427b9baa21cc79d8b80815b03040228d8d014a1c2437f87050e2201b414680ad1f7e116c02d902f059e048c5a38b431ada09ec3d1445b99d23e4c68c427b80b610fc0bd902b016102b63c880451b1a029438486ff0e0a1c4438686ef1fc6119c3768529051a036402990531f7e2dac13d8fdb088a116c02d87a31e92149c7298bab1c2a2ea473c82d70ad211cc34989010b7609a405682251dea05bc1928b4d1b61116e02280a50e121e0c37f87050e4e1c34377806d16662cdc6848d1919fa017c47b8cf120923bd213dc06d008a029438486ff0e0a1c44376852b0a5a3f8c14680970792116c02d902f1dda10fc09188f302f602c40ca827b1d4e2dec3b1445b8f1201145998b3708b634625b5c045014a1c2437f8fe308ce1bb429490530e1a1de41468b6b208a016c3d185271ca63a0c1618b7ea08b34246918d1902c2017c82282c30a4d3f6e74087a31a413efe2208fbe96d7166402280a50e121bfc7f184670dda14a4829870d0a1e0a347ed8b6b205d413632c835e9fb7348468490311a4523de06888f688b7017c22d85d10216020a5bfc16120892dae091805b0e121bfc382871100da011404b83c90aca3bb421f88f302f602c40ca827b1d4e1d8c82a85c116fd1e460228d8d014a01b45b58fd088b71e2404b83c9086e1e142e8904d08b62764801879096d701b45b58b6f051a01140578deb0f4611146f18fbf880a115a79cc2bb1f7d36362bc8045079208ac11f904f1fe236340518f370eca1c2429484670dfe1c84829901d1a9536360a7815302ba36342a58d4a91fb01146f082d111fa14a401783db1fb61e1c08f87031e71415638687d3015e10fc8115049a0920c9c1c781711f72002c0d98762a0a709541ac501d824a4072828c67b02d94076043901d05c1413e11f806d1b9141363c484910ba1412e2a880a2a093056c823c3271f72003c09950458cba0ecc1af50439846100470a50418cb24092818c65d20610d261878348a07f315c81ec4011d0540ee0c981e6a07302bc051503796262c3c180491d80b6) (q (ReplayFast.packedGroup 6 0x2fc67a85490826377a2a4c0c7182602fc67a80231bd206b4028840d1b6e256c30b85490a3e24b46f180630fb202c43898707082d1f660638c13017e3f1467a44139bda37241a9c24b04d63bf2063c28d004637a412588a70e0a1c2437f878301c6377c3c4803900f613a40d680c506a6031c1ed84670c0a104c2028de300be196c324808302161242209c1ad0bbe378c02f87d886a70ffc71040238046377c071c40b1a15008e6f680231afe104c384878301c637ac2b7835319ea363468583ff07b614a4341858e86a7110c0118d7f08261c14388835318260c1c6f185e5880e115a1a9c0231afe104c3828711035a3b72071c0231afe104c382871101c6304c1a9848588023efc6f1435388261c1438880231afe038c60987090f0606b406384671dba33d44768d8c81c706b405f80c319ea374c0b98f72818f1d6464940239926110c0118cf51b923aa426a80a116e22db47a38b77015e202c0a6803101aa3adc2188f251bd619f40838d35090a377a011cf471bb6372475485e51a82104c38487211b3e114426a80a100760494286880b029a008c01880c7156a3adc21880e30ae6119c1a9869e9d53135405084130e0a1c440b781831d5233d22f2c4d50142104c38287110bca22ac3798cf51b9205bc75445e589aa028420987050e2237242f28cf51d523b6e0b78bb588862ed2754c1ad01663de413c8de31e6637aa5dac4d5101a2d322f2c4d508a217940c1880c88272ed46f684131bbd37b60228c928827324c01c8412976b324c05280a3029e13242718683015d23f63ab829a88cb132477386930926266c7b24417849602947c580451a8221bc6ef441387ca304a0d6c413035a33d421c8fd2882710cc22b41ad9f7e378c21b8deb086a37940d68de9013e10cc20b8b7116da132405f80c108ae324c6098dd307fe00e41258f931a821bd423986591336221c2e38dec835b027c2198b7116da06b46f18435086e37946f58c930ade02fc60984c916462ed47a284651bbe16341158412835b23f46f2843b1bd6027c79980c11ba606b42678d7e9caf1324341816b09c50f8606083e11ba538862008fd71bc537be22384569ac7104460948ed8d0634d21f0c1ad1bca032c6a08b6d11d906b66c68c931ac6027c0ba8def18c625e46a080031c421c2438587830e6e06b46f68447013e2dc45b683e11bbe115c7f683ff1ecd38865b88b6d0c8e0f846ef4def9926358c22386750e16191c6ef8de18816115a6c6cc931bb637bc6f280c10a2e37844138d8c9bdf04bc2238b7116da027c7b088ed02d937863ce8d9f817e304a6c6cd631eae37226b1c1531925149601c80a883fb07f4292855e860f05cc7bc42cd860e037c1664ae9943628643598a0895af358c56b8ac90d722ba26b9c24d046e37ba56bc6b70d9e2b5a53eca7d0d9e2a2a6b1c6cb0d921ac45664d2d80a60b440f44ce5895a3f2a247c48f0e252ed61e68faa865f190419748fd880a177a08cc4630232035a2dec05b0b7904c638388fd000e04c21fdc073089a0fea5d8c72902692e5600287b496ff11f407f4b7b817a01f25b9c2bf0576014c0f34b6f8462041a591c56f1f552c8617982e716462c8412b821a96430afc15d854303cd00260058008933b2c740b98b2093170ebc4544195931606740ca89ea931726740cc898a96d72d645a3c2bd058240020e6c047039908a60b58228964305bc15e82c1163a2c840be814d09aa2ca259bc2790ada08ec3f24b338476041a591c2bf0576150c0f442298d0608a2578c2f305e20b9c17a9036950f05a4110c4cf044100460a9801094f305840a98d9a80231c9c7d9801112f129ce068833515e11576291855c93cf125412a497582de0d0c0d448ed813e23b2243c2351db50f861e6816b0d0621bc243892f07c2108427248fd847e0292476c4510992225c264847d08e634d433e88ec88ff131423f827c91eb25d43c3425581aa0952434c3151f451f8e211849310d11eb626a81831f1907b634181ec8ecb035455e47638cee17547cd858e8e0711e433b8f910baa132c6b946e98cee165a22ac17518c6131422a465f82ea23d232dc4011f2517de3ce89571e6917960c18b4c8b2b0c3c10541af9e4a06ba2a5c0431ffd14c666182511bbd149e44f81c3115d0386023815f058e038228ec51d049a08ec6e2451d9bae08dc6fe41cd858e073227dc23d208d12f62f2854c896f2c8c590830088cb0f4c21485931d52164222ecc9d046a32da22ac7290f5a140220dc43b16e510260aa8cb887f3164c2cb85710a9902be0578dc90476376a07ec16b01f907b6022878103da0f6a1f5c16b0cbd0eb623e8f90873b19ec7a1438f8cde279a113c5e31dc106f61688053037904ce0998137001e106c113435982a605846cf431f80b63cd2186cf8302950b860ae81611ac509de17287050efe187212ac46f08c9084e21f891c8423084c1088300837b0f6c1ec852908ce1ba209dc47d1fd9033e23e84e0815f08dc1268e0080fb030c05780cf037a02b4022828d0276095403e80a51fc61c34233815d0a4e1cf43bc8f371f2214a462b8751186e308c18f83b30ade3c2c2c78c130cb20b1c0d8900b038d095605780cf037a04ec22a815d1e6e14a43a883ea827704ec0228bf504aa02947f1902f0e0a1c2438887890dfe09dc13acfbf1ad909561158255008a) (ReplayFast.packedGroup 6 0x3ddc18d80bd07d203d407680f3016e14a41ff82d71fe23cdc77986a885af32e416b807105b1050e41e8851028617ec1a7834903e2215a18dc9b513920b144e14143908a20f41628850821b0fa4186835901ea02f430d8315095212cc5058a0313f6278c0868509143e13c40a185cf0c0a284c7bb81db139e26fc3d2831b1e721a9c3148a971432285c402859b03e21f042aa47a59416280c50f84f113c60e5c1ca850b13aa087c70d4143861a0d6407a84b3141612a4501810d0a12287c278861b13f603640a18397201e26c20a1c359017a0c3407a84b313c604342848a1f0c82282c2548a0309e20ad430d89fb08b2188c42f885d01da0c5418d8f390d4e18a454b8a17100620143dc87a50a322b0450989b11bda02de05b8142821b0d6405e830d01ea12cc4f1885f10ba186c4fd84a91406282c07680d905ee06dc18d8cd70d4e01c40a189b1021a2b0427987a910122a5c50f86d7143a180424846f9909e217441d82c510850c3607a8091062a0c32079c0bd07d203b407989bc87d30c5407a809102590d660a788690812053c05e80ed13790c3e21384e0844f0d6411342c583de165418785fb05890b666308c830df2328216bc5091e7218ac7d88b7d175e2cb411d8a2a822f10fc2b287d881eb02f430d881b0c2a186416b82d901ea03cc1f4887308120ab41578117004526f62d989b98182050a08bc597137226f450889cb022e281450a49bd937a27444e489cd0af640324dec1c1137a26ec2be900c937326e44fa81c1138d0b5e40d82d7062a030c096481b8c36206c38e4409938a102464149c582a605846ce49b38c4a189c36e48b795d222dc36186ab141d22de50e86c91419202e11d82531c191be6193817313491aa67268e0b1986201c11d89c482870e5c0a145e38a1626ac72a45098c4e0e6479c434f872a18a41008f388287050c0c4430d81e604b214fd00102d9089e0aa8c84842332d411e8c9a828b1aa45314143861a051208bca1513be0d3c4e540bd862a0e4c05e811705b5050603e8d10817b0e4c37c8315063627fc4d981430efa202c19c82270282009c05e86dd095607fe2218506828307fc37c831507260ce411383bd13fe26cc76781410bb60b7407a85090576178c10886530bd6202c7108cd70406107c2dd855a83ff0c541c98339044e176c16e82bb077a178c10886530bd61df471086f9053e07fc45b8cd7079a164c2a34a058afe39624ffc117103526ce754839313663a7476749b38842109c5a649ab935626cc4ff84ff141d26ce27b84f3140926ae4d689ab09e226ca754c31507260b7408bc5db067102f61c98e210322045c1de8071017a00d4029812c9c4306dc7694ded8ee63b0266bc0f519ad37ae38f86fa9bd315dc2184de588861c7a194c17d06512bae0228f271e91206621c900504d2122c2158ee684ef132413b481580fa32e2082c0630872041224bc17d1345075e0eb8aea8717193434e41cf813e114c75f40758992125c1c28815071601d440c41c9839e00140e448079c160c9c6d347d7879e110421845cb8b3e1a2c2e587d7100d378e72e8dbf064e38926efc1c300452d36767833901a213646db480d89aa2d34379880c9bb716ec2da8dd38402157a3fbc1530fee1c148094dcb88f634d2575c31315652a161cb819095071b544124a2f8d722baa2fec9d70522286a015c5fd00563db2515ca29150628ac27f8a8e94532a1451484f1145d2a1627984f71509372661b8dc38412008a590c52f0045015e02b8b209ae7090c6b949ed879640524f3c24b1b851fc621f87f08c0f08b44f6453f81a214fa166c60705990cbe1c6832e84ab132c12a44d789ae279a39ac52d0e6936de0508f54813b027476842d382420b4a077c05301dd367e00d8f5c9b1b10ac7b44d7f8c9a10c20f5c40b03d5358e38286469a831c4c38389e884d3018c349844f020b16ec2da82690aa6041267ac43d01321c443b3800d1e91324e2b2843b1dc91e161e58784982700f410480848507180c1414b7b8b6a180c49d4b778822115a5b8c5651f9d2db6211858e94e710043b4440380aa100a4d1c43f1ee51f6611f8f708a2f092c6e544859cda38c42e38e70882f0e8c34f435d9fd632320f6c9a30161008e0118c9281671c143888f488047008c02280410072377c6a088db182501de03b855c804729cc0598ddf10de35041f28c13004637941ae8cf502fa16f40d6cf630e2502ce05981ad0186121460941ad804637941ae8cf502fa374c3ec84168167008c6f2835d19ea05f40d680b3182616f448e8713024a35045628ddf00fa07b2059c0b316f60f946ef40b3804637941ae8cf502fa06b46e983e51bbe07b40594417835a02ce3898fc5016507b66e98a730e0e105c0528de9045607b428b4a739ac60d741ff807b018a01f47e04979899e40a21aec35d1bbe111c6f0435d86ba05740a98d411afe0f8623e8ab486bb29cc6a086470e0a1c9c1e480231bca06b423e8ab51afe0d7455a8d7f004637944bc83e11f6d2ad6267816709c116b62d682010ab929ce05f8c131bde101432d8de291db136453947d98e0e1f0c6e444138cee138a011c0231ba63f4405580231ba6324c22180c31826016c209854987fe115a209c0231ba6030c609807d059e377c205886f1a81008e0118c92818f09cc14d4023818e304c0118de9035a))) (q (ReplayFast.packedGroup 6 0x138a100c47909cd037606e815d02a231f20fec5b5040216ea01ac1fd0abe0f4c01a41ef870e07bc185820e88ef11dc244892486a7092c13583530ad2001400082231d42238a299c5330b9e14da2e5c04b1f1d046613582731c1d0146028895a811b023408c8cdc811f127c047850c897718ac25d45bf8ade114c7f088e912c6073a03ac5df00e916ce38689e88b2b096c2cb4517808a18ca0bdc68302f506be12d81ae89cb24bc1dc853c86c313340fa84e482f7293c1b0817a8a172b8457186c1158d03d623380f4801b1c442b28767001a3aea284c8a1121211bc1c743f78c5618a41fb44d98c663a9475d4309896e164a015c30900551346332867111d112de336867f11d112c611b8aa48357144c0d5446d902a3932230c4d5028d106e2b2841a885b092c75787c70f9e1c443878ebb000218ca1fdc167099e375429f819087f311c477f43e993b6060426280cb17621c4a1dcc0d300a605ac168847702050e0e22184d108610db6205894886c310ac79e8f5a86b301143b48fd8869f15bc4c0434984622e543e1432f863a0d8a02ac10100aa014c2a643178c1e29c216fc60f062e0b7a08ec11d1fc90b3630282cd0a6a1eec3af42cb8c020b2c3b086f70f3e1ff423685d30cc10c6e1c588250b250c5600280a8861b11042f24245848a0b045cc40f58a5203d216ec40100f90b4e20083f285832cac16082bd05ba108422182f505e2111c0c8814d08820b4c01f8b3517523d045ac42dd9716115c1ff8b2b018201f216dc2ad0dc90b4e1698af085af159421f8798820f08dc08342d381862e2a122cb8b01862e2c17982f105ce0bd481b80c10489097e3888edc848b038c59a805b05e20bd40c88bad1e921c4c3948ac5168a318c5b5405d857a0b0426a805c84733a942de4227895a1b92101c40b05e60bc417382f501822c74685886f16522c7c0618af3032232ec4ce8b470e2612dc39484c51dad032617982e7043603220f6cb25047e2dd20efc039110d075678e8ea11dd907463f688a6829305d407bc6890a262922079c40507f5035601c80d50149035e139843f03d903564ab901a816f14a45b940918376097a045c3b7149901e6635802280d7370c578404f809e01e41b6836f062a139c07b812c809f01e41b680f3077601ac212804e80d7109c550404f811601e410182d1009e077c0ea836f006a01ac2f38f4301ad01ae101804f03aa077c0458035012201e407983b9062a0d841b6804f03a20eec10182d103aa076c30c82bb016e03540a485eb00d602fc7ea8286829302dc06a83b90bea13640a480bf1a16064208ac3cd07a61532079c0c301e503d6022883507bd01ae30c82bb1efa01aa079c08b062a01e410182d1009e0db41b0836f078a0e6407980f508c2045406b40f383be075407984e2822b0e5c5b040f583a201e404884b50c56022c02781df03aa18641b0836f0576109468581150ee603d40798226822b12d42318fbf0229080e027831502522f62035c2bb1e7201ac10142278cae23a210fc3f9078d07e60a9815d1a5107de1258d4482f705ec52741d387321a820e8c07909620db41b784e6823308e4122811882870abc10c41198466322207ac42f12d103ce2168427006903b60ae8d64811b145c11c404f80f20db41b7831509ce03dc096807906da0dbc2738a65009e03dc1b5846f01da10b421384bf099e133426480d7011a0b4c5968b49175e1cb45ae40ed80f20db41b784e2811b013c04681d0816f046406b8461096901e618a8079016e0bdc1de40bd883e16fa05bc0f5156203cc0768397070602dc2848079017a186c18a82271566087c0e985cd05ae0b6c35381431426076c0fc41438c360b742e6814305ae17ec4d489fd13f229d40ed880513761fac0fb42dd93ee17ec505421f8db60f0a0e9c079044e207407a8ab101e603b41cb8383016e142405e861b043e0b6c35381d3135612a438e41d3862a2acc0dd81290c5e1f9c3ff821b03a6274c4f289e10b3e1a3a16dc0790785087e07980f5156201e4505821f0d4e0f0a10fc0f301da0e5c07a8ab10a12287c05e89e30c8202dc4ea8227070601e410f85cb1431087e4f18a1f13aa26c453a88030ee2087c16d89cf045e091c65042db943e19040eb81f8843f38a4197821f1432273c14881d7137d0b663fa863e85af17e430289fa844f03d4558861b09cd07e650f89d5143226fc14885ca83a718bc3f387ef0ffe1d0c54b89d7138217f40f78594828726944f289e309ee1a3440287eb03f207dc4ef81db136d03d630d80f5121a043626784de81eb02f40768397062a16cc16e860f103a142403c86dd078503ce0a780ed072e02dc2848079017a186c1e180f30b66139c7ce89850cee16ec13180f5021a050c0aa816118f1050e11e815503a6050c0b08c7a83a70584643410d9c52250c08681431b42054c65e41438b8609b4536410d9932054c6c340f5844e3962079c0790786142440e831505ba183c36e40ed862a01e41de40b780f20c541ca83bc80f30c5403c82db0bb20c342ee8a6b0576228203cc3e901da0c3405e89b9054e186c1468359061a06ec08680f507d201e41578143095218b437c8cd703a606dc18d85090bc626ac2858cd50476386a03cc2af00f20ab400b4079854e0fa409480f5016e0bdc060840500f102de30d828d06b20c340dd810d062a) (q (ReplayFast.packedGroup 6 0x245c14885c5061223140dd85330f6e1ef43e68dd3122518de05e82050b9a00cc00f863703b218fe03c891f0bcf245c361890e861301e421483d3005a107c15d8a6f03de0c242c686271e29149e2e683cd1c6106fe29381bf0382237a2e7c42907a60f342c9858f04b61a321d3c3a5181904662f383a7023209e46f843a799f609b468040bd80f202f432b866d074e0c7418c85cf0c7e2262336c07903de1b0444888830d8a226232bc3cd17322e6c32b45cf91220c6448b41d98b9a0f3471883b700f102f62e781d9017917961178e0a83b301e42e683cd1c622e645cd84b71c9a0ec441781d9077f245c48d86c9121d07661e68e4d0b9a38c403c8429084e107c0188f7f077e16e41cb83931cde05342e2880711fd02f62e785cd079a38c403c84290cda164c2c781ef0bca0bdc0ec80bc8bcb17341e240bd911a0f34013841f072a0e641cb887b113602f405d85a30bc9173e1e983cf031e157c17585cf113201e4448866d0c7f1af444a45cf8aa617341e68e3117322e6c03c84b70c7e39341d885ce8c7f0f4c1e786290abe12dc1758ec68b9f0f4c1e7863f1225085e21483d3083e0f3c2e741d983b2085a360c3210cd91aa6313864511d11a6e7168e07046232fa346c60b0a99173634783d3085200b420f868d0b9a3c52347c3cd1731173621480790b9a164c32b868d879a2e6a2e6c3d3079a17342c6860b055a07ba33fce6f1c1609e4688466d885220bc1b1860b0b1d178617385e106c5195e21483d3005a107c789460f92960fb473046019122070c47241ef83de25ec4bb86c1122d17f62fe895d12c21af44ac45fd8bfa25ec36489828bfb1b0c35f89768bf7237435d88ee86130c2435c86cb130d0c2649186b1123507be0f7891f0d7a246a0f7c6cb0d8a260a05cc6cb12b901e61e68e7119c2195c03c81ef08522ef45df8e8f061217ea03cc601079e01e467085fd207e02b203ccce10bfa18041e7903f1c92092c0f785790c1e18043768529116a02e4307860103de00cc62b80790cb634b46bd46018c1e030c67085fb1c9218047128e4919c2198405f8d228cc308c402286608c0333841e686011c2202fc336466184d63cba27dc7290e9213ea099c327026517ee2f18e4903de39741e1898a83df07bc670431b87a60f441c78d1c83df07bc18d80bf0bfa08ac7f787090f06119c2fd875883df109c27081ef084e0dec26f431b8c1e348c11585fd1fde1c14388804503de3d047bc816f1b7e109c18d4601879a33245d28ba302a605743308dad1ad623a430084891a3919b65038d168cc30f346648429083e053c0a987e91b5907be67081ef079a39c432bc3cf018201f4061903e8c5f018c575461b87820bac2af41ef99c207bc1e18e490c1e3974115841f075e02e430d88830126115a30dc1ef1c923974115860f017202fc0b083cd0522186c68b8ef71d2d186e14880451e5e348a05cc3c31c92397420f80c508ae0ffc05c820518ae078e3ce895703c502e61d783ff079a220c14888c50172219c317861b188600e402f8f070f39186e1ff80451fde1c2437f901918ad07be3078e5d0456186c72480c120120aac15080c3122e2244467865703de31945eb8439007e10044ac819f034e24720f7c60f04563fbc38287111c920b7458d8b1917c610e44af81ee8caf0f346648d1718861e7438287111ef2067c4ac463f831e220a1a3c61503cd01e61e78e4918ae3a0c03c8e8e868b0d14454834711b10d161a28343113d18be0ce819b121d18b640981a71111186e1468e5d07860ebc48b41c7801e071a307c3cf1d0518061e983cd07a22e8c5d2838e8bfb0f3473845fb879e40fa2a5c6110a8d1186228809f09a637a21eec2ed108d093e0118251049e32e21b2c1630a950c6e018814706ca0532088c543009214ec7fd8b2d0a822cac4b18111027f1fec26f41118ae6096c52740d38ade015622285ba8093034c63080490b0e163465c805518e62cb4595853b0a8219dc3358ce1103e0ecc08884330886111466a831b19be05f4289868908aa320c5248acd04aa046c54241118cd632e4639815f165a2cac4a880a11942320c0b6833d064e2122069c0490b0e2cb4595853b0a82027c223895080930154596853b0a822cac4b184e302da028426f846718e6150c66180490a5211bc79287d7022233346578ca101a6318477887130f020f7a069c049017e37bc5e883ff00be049447a83dc80ab17ec2a18cc300aa2f4429d85410a523efc66680d3013e04fa069cfbf199a17ec02a8bd10a86330c29d85410a52034c09fcc61007e2cb459583db10621dfc0b7817302fa320c66a80d11e2e118409f8de481a72cb4595853b0a82111c069858712a1034e5968b2b0a76150406945fb80aa2f442a18cc308023efc66640558a76150402a8b2d1656034e4b186f480ab2cac59681290a8214ec23e8963075a19ac40f80d300aa064c14545df83fa205c2da45d38ba6177c54786b11515179e71a85e58232345225ac6250969178e72e82471c9105060a08d048bbf1adc3648a948ba72a4454986b31511173e17b855f0c0515862af85610a461a6c22785ba8b9b153412b854681af170c12580d704e6000476240b3816621aa171c5190f821db417187d08a6f191430486d50d090e1e36d832e83af0ddc0eb42a986320aa41de430b86220dac1de420f8992) (ReplayFast.packedGroup 6 0x166c17188050d150b7e213841f0a0e0ad4278866d034e208215ace870b36244c0d388288217187c4ac88ff12ce24cc416894512de0ad432086050a32042c2788eb0859b2564487829511110486016853701db03b403c402d859a12ac0908079059a189c21483d3005a107c05c83bf1e25048616686450c4e0d441e983d1083e1b5c33886790c1e134422b8cb10582104400f828d05ce086c5c982df0b1a0484035887f11060d0c43e42cd803e107c396866508ae183c16686db0daa0b9c160828d082212b425988630f461b8c090806b0c5a220a166c72d0cfe19e416687350cfe107c213862b05fe225c5d784f30c7e0304542474381260abc10d472d80f2149c39680788c970af432586d48e6b1be426846c183761b0453581be8e5b0e1c07646f985ce0b0414683bc8def23a4333852700f11b8e30883d3079a00cc00f85470a9a19e42c68f208dab189430488e8868b0dcc80442df868a23c416f88d48d830f4c1e68ff88d730dec13146018c02259a255c6090daa12aa166c2fb05e213420f0c2cd079a00cc00f81e08c3318644c143bf85ce0bc41df46b184e61a360228f2e8c3706fc01145278a4e261c30d897e8cff02e4371807889e719fc4b284f310ed19fe33f887109e221b233fc4f709fe24f21a8c3d307a20d4230cc9770afe22e20f0c1e1078d077630c83d3079a07742a643c5883e115a1dfc2c1051a0f121a8c2bb0c2a17d216fc351114902e605c83be81db03b416f890e8cdb242c27889228c1b183444d463f85de0bec1de45278a4e1adc358895c8a4f149c4ac46378c261aa230dc6b10d9225922fec3d3079e009c2ad459f8b3e17f44bf459f8b3e168c4b7460d8c1a13dc430460f85fa0bcc268460d89d213c4306888483fb10a42c78f770b2500d60228f28804f10a400f802d004e107c01883cf03fa00d42da411583b6186408a460d87a20f3c08d849e8387070c31f4485861222f424288b486130c242bec57f0afa25b21abc97b08520f342c988b5078e0b340dd88e506ae0872279c4f3129d17f62ce89728bf7166c46545b1899616c22f6c42b1f4903ae01f80ea87070f441c145e789923b7a2a7c0410a9d103602283da870f18241c34051881a01422f2c3991f5d17861608b8280cb1054032408180760202134c43904d10026000800888ff026c23f45cd8aca1cd22d8c5ed0fc516061e48ea68a9f094c43a4179847a05e20e2c43b200506fe0df888b10fa071443c4531895a07be21384de83db079c6ef41c383da01e205ec1c3029e02f418d40ed85be248c35b8916817b03b431283d307a2153c076860903de070c0a780bd084e0f3401886850c96052c298815d196a056463e45319aba34bc0ad8c6c83df07bc07681c3029e007c0188abb020512ae2f086a88637109c27141ef832603b20f6c5b112f61b3c4b040ed81da0c6c0f680ed81da01e40f780ed123607b403c80bd01da070c29884ab12461acc4874531879a2e7448b85c7048912ae3228627029e109c474861309c107b62558078838707b403c81c309571b2c36689588387070c0f6831b80f216044ae42cd87a60f3476141c3838602f4019801f059a40ec1e983cd09550b7e2f286cf0d722592166c07903da08142e681c30b620b320e1c53103860c6c537816b05bd0c6e0e181ed0a6203b405e807903de01e41bc86150eb60c6a0e1c1c303da01e405cc581017225622c0c6cf0d9a25da18dc31b12ca1ad44ae431b8d9a1aec4c341c383da02f403c831b0c12070c2c085370a0a222435d889a8b9b07b403c86630b9917964bf86bb12b1173644886cf1111160631283d307a2153e2f0838e83870c6c30485310a9e14a40f680bd00f20f340e185ef16ca1a141bd81be8387182431283d3079a0f441c788e90a6e192c2fd81c31bae0d0c47c86bb12050c6e2a785290b9a160418d45cf895a137a2e6c1ed00f216c636386c512b1160621385808a9f07b405e80790b620f4c1e6854f1ff2254c366896a8a9f153c4a986cf12cd16c60f680790b6225b436289668b6303b405e80790a9e07ba0f6c53101da02f403c891703da247c07685e700f107b61e983cd07a2243c35b86c91246246c3138537071e0dec5ce81ed115116062d885048a9f0f4c1e6854e859b02f41e983cd059a12ae3058546859b06ec019801f0326079c1e983cd079e14140c7860d12e20b3425984ab0c1e24aa166c96d0a3224dc47582cd1065153e305854e8af70f34736453387a60f342a3453181da213403c88550d9e216a293c6b312ed0d1e019801f0c220d1a25bc39511ed12162bd88ae842f14c473640ed81da402407680bd079a121415380c10422227433f842907a6107c1e782170c3616e2108c919042208fc4058dfc890b03b41e1431b913225b46ef88ea8613259c2c0897a83b30f3406e40ed879a02f473681d906120ab42428cc301da216a184c3cd198603b4420823f1c1503b61e68b99173603b40a98da711da0c6c24488e883b30f3405e8e6d00f2109c1b883751c16076426f8cc308f608fc19788bd0d7e22e20ecc3cd1c1602f47368cc3047e22b205ec5cd017a01e41e183cd17322e6c25b85cf0bf902f605e8079079a2e6c5cc84b70b9e07ba05ec1d90a4e02f445483cd0bca393205ec5cd04ba02f431b842903ba163a05ec6370a4e076405e857900f20f4c1e7858d1222))))) (q (q (q (ReplayFast.packedGroup 6 0x50e00f8f18822b007c2d7410b803e07d2081c01f1f5503ee00f8db681df007c07740f9803e10c2076c2351d6503a63ee8f0481cb195419e40bd82b20fa205cc4c91dcd024e15b82b90dcd02460488a2314620a4451e4091812228841498a2481230a3c14a8a32811f06540cf819b032e263203cc2c7009f38ac0e6400381d2000c072404984f61a0c5c0403186e6098a016c01f127635fc350402b88163f52013c1531dee0c1a00fc02d079a2e64013802d017a007c33386d4804f0f14298801f803e00ac024401f8056009c00f81bf0062244c02782bb057a23841a188fa809f007c0188955004e00b405e8671084e0f3420f84d10d5218ac44b8973128213c45cb4031804e00b401880bc8057009c01680bd0056013c018c6290061013e01680bd00561b5c013804f054e03e40a1821d09a1013e01680bd0056009c33c863f0063050c268402b8056009c01680bd0c4e109c1e983cd079e2e64027855b0d2223a401884de809f009c015804f003e0f4c1e8897111c201e41a588fb196200c40f74079805a009c2148593079a39341b8831a809f0c44214859306d607f2015c02d0dba02f2013c02b005a02f41e983cd079e009c0f08227009e2e6c04784850ab617f43488350804f109c1e983cd079e063c013804f803e00ac458896f044e07942be402b878a1044015802d079a330a015c093045600ac1e6802d187d00ae1e2801f07fe00b405e8427079a017c45387050f120fcc3ea83f5086a122c0768ee71cdd007e01683cd003e39b405c84290b2600ac21480b903ba163a015c091005600b405e8429084e0f4c1e683d10172163c2c986e50dba01e41b886270732137c1de861705ce0bac4748cb1009e38c47058e4d1cde0a1413688c311a20d2c46040b9812200b432b4091803e089a019c103095e03ea018c4290c26185c2c7402b803e0f340168e6d173202f45cd84d10635009e05c8ecb09bd007e00f85790172007c2bc83d3079a3b2c0f7401f805a02f4019801f0056009c242809100621b74372828d0732042c18581e682170a342bc82668123121401680bd0dba1b941cc82a88063121401680bd079a0b6c7184027879a00b4013803117322e6c146811512ee22d415082ad0556233c33f88910c8a18dc1a889330c020b12018c027005615e408a802d017a1a9c1e6897712ce22d428c85f9006222445cc86310fde1eec29a81bb0c0229ac30a86a90cfd00c62fc802d017a1a9c0eb88e51eda1fbc3dd80910a69009e2bc802d079a009c2e1859b0b3a38c4019801f00620a8415682ab1192234c0a5887b0c8a0d440f688c08063045445f889d0c4e19141528351011d009e01680bd079a050c737810b004d00ae01680bd07a60f341e881c3005600c40ec821d805a10a41e6841f1fc22e82018c02d017a0f4c1e683d10b8600c41dd814b03b32e64334414b805a042405e4031805a02f41e983cd07a22e142f08668805700b405e8341022a1a9c213803112ee22d41bb837b06ce239442d814b005603640ec41c3805a02f421384850dca0dc42714115845604540e1821d0612089e016857a843b045411581c303cb00b405e83d3079a0f445cd8b991cda19a472682531985070e2148590822b070c05c822b005a02f435383cd03ca045473683c70c3206ec3728357055e15fc71888eb049208720f2c1c3045607820e1c22b005a02f421483cd0b262e645cd84d0837f00b405e8679079a2e345c784d0828700b434741218c5612d207cc59f119e167c2fd88d281db00b41e68e66812700b41e683cf1cc1013e01680bd0d22009a024c6e5038500b601681ef005a01240e1841f044e115a024c04f005a10a41e2812101f201242c780ed003e00cc0f4808f0126050a024c04f08ce0f141ff8121029e37e401683d3079a185c0df81e506e201242a641e5809e0f4c1e68eca837f10a41e983cd0b263b2a090c427005a138a076c2ad06e2098a064c399063a1b641e0408f879a3b641e3861a80f310a4156859280d70bb43ae404f83de00b6019801f005a01ac05c80ed05761854354867f06220dbc535807903ca0ab406483bd084e0f441e782f9072e013c04784b8819301ac076861505761aa433f847d103901e6076806b078a185415d86a90cfe01e40168411019103b603583c5082200b409080ed037e19fc15a8636837f02e4019801f055e086431c81e906e60aa2076c06b0242184c01680b90066007c0f38023037e03b4354867f06e60ab431f86f682430f1403c802d01721044019801f024203240f38023037e0ab435c830e81930f4c1e6801f07a20abc18c82190c72086c06482fd0cd20ef2090c06b078a19fc208812104ca1aa415ac2e705e60b04146821a84cb19cc03c412180d601e433f802d017200cc00f81e7004603b4085c6730d5103b61e28411005a0f3c1608ba9176631ac58740b987a60f342a5407980d601e42938627017200b41e983d101da0efc1c740ed80f2149c32280b907321a141aa834704ca1b04011406b870e12ac076810b0c4a00b41e983d10cd20b0414682f305ce107c22b8427079a007c25384b3082217f4013821b0a0e0324166806b1122226c30682b48217192c304802d083e14dc09086a708ae14cc25684a70966042c4b28923034e20da085c0270bfa187c08582df11f224c44a9893d12aa0e3432084590c0a) (q (ReplayFast.packedGroup 6 0x39a300c5c50da117f613c8df28baf209434e864f09bd0cce2eb83328bf335043fc436598522c04582859f18810186319870d0e0a1f4c388843f0fe200344d186870bf20182001c24d06ca1c34384873d0e42000a2fdcbd3184517e60b789dc8afb0b04592423d82fa05cc640422584e615f2058c565087e09e411e8327044a02c2224c449099203e22adc3b709e510a62ad8e2e857b1d2415e425588e6124c12a816c84ff09fc214869488f711ec78d44fb991e317c64e84fb18fd03b638686ef1ca6008c0768e1480c32c2c5ee8b0900c22fca006c7110019178626a80f88b5716ac2edc27304d6388a2ced01302e616722ecc153180d16fe5b78c22893b3aac0d4449b899e059c0ee42938992113c14980b90ef61a4c24e849b0312266c2df45cd97fe2f245ed87f71ca9172e0ad8c068b7f0e5c37045bb80f216ea184c6770dd2164c3bb89b309be148418445bb912e3c922dbc23703623bac7f745319c8e09e46fb44fb82e62a92247c48f016105560aa81731f2a13ec38944878a62397a1fec1531d250eee31583fc867339540768c20839b0ce432983ba81c3121c011400381c2000c007846717c20732293c5270de50af666c82bd192116ce7bd8705147d116e38d845a80c301842a845af848e08c46fe45ab99fa09b469045a9848e2532297c52f1c9e16ca2cfc24b00c202922cecea51345165613582731949163646b8e59049632da242c6890909018638680610e0916061238935014d15fe139826b1c3115f613c8c968af73dbc71d435d96420d721e0c42b1e96240216ac2d50781158602185b68ab73824288c273087e15b4118830f0fca1c4c28845559a0a391c6fb8eb300450ff631483fc896b0ebc25a44f789ee26ba030c7570fa61c44030455184963e2a299ca79014d14c66868e4b1b460d361a6870516cd149e29f8ef916c514460008eba8a170354148868c89ff0f2427f849689fb1b941cc86dc801b00343f884fd134514167ba8c9c808f1c4c0448739008d0e4621e8352823b00bc08e41e583ca0382181c67b06e21b92030c24b0b861594139843f085a035c75d87f10ff2268c4f885a903e2155c0308391060513fe38d82d688d31a9c23443cd879a28bc56544f384da08c418788c6826708ec09942598d0609644c0877703dd097e21f825e89a3409c2a8901286c305f465d8f4d06c10e2e1c5869d0c9e03e225ec0451fde191c115814f0b2e1ddc55144b5824a2de2257c3c3039e2b1a255c25902f511a65728f9f104a11a41e7448584da15b4242860689132b947cf8ac6847308e445344858e9e16aa241cae5148e13fc56e43bf95ae0efc24186cd0d762bba241c3bf15ae2b4c3598ace890318241f4446b88561334265881f0b1d0eee1dd8ecf014203e2234c6a30d3a0ba42ed8362845310845bd417b845205ea08ec01b02390f3636283cc85fb133417e431986321d0a231c0970b01118623e901e80cb1e34032445d8c463bea006c099001905ee0b5817a886318842e6442985ee158216bc09905ad109e5478a770d5e2a3208ec463023a127a20fcccd00fa3982207c40f1a1e05cc6d2440f82fa05d467743d18d860f421f7c19306f90fa60c9850500390f4e5728ae30d5e2b1a1e8c6c90d9e2b521e7c50b079e2b9c3658aca879f1b1436186bd15910f3635586c31599051649c814514bd0e961d2802c878b011431a43c1890603fa1d0c3a5074216ea1dfcad71d9a2b8435a8ac6845b08b42e543bb8caa0ce21d9ca5514c21abc531439382fa05841b0438d82e63cfa1c0c7330e621ca438887f286ff0574699433790720cdc424436f86de323c6ec823b1b8d0dbe1b7845c86e709742cb40e7858e058c073436f846e09346ff43678bb212f20e3c4cf031d039e0e380e686c3144c407435785e21be207ac58f01ea137a11ac18f099a08d429d85410b7d0d564138f5e86a33c0c3e1434988d211ac3dc4347808205743288f4885530aa4471434384b60f0a19fc3ff1a150a0e14185b8867b372471443239b8632ba18ec2f7102e180a18dc23f0623092c60d43098ae61fea0edcf0110d5075e0a7812903ae3f3478f8d9a83af103c2408881061221940ed81d6861f1c1c3a48348861705840ae8d608613120409480fe860f091c1188e0485fb199c26f42fb8d061652171c4891eb50b7e341816b04b60b441bf838107260cfa16dcc6718c631e2082c69902090a962b982a4859b15b439542c58296006469a42bd8c0e327a15dc3e518b90aae1558cc6857314a420642b79b26354c78f8c28856b133407c4003858e058c00142af819603a2155c3e517a906fe3fc81bf0e250aa638c826b11f90a9e2ba850883870ebc11781c281d3018c0744295889e0a52152c4d301f10a56269857701f1042631f810885270bfc17d81890a210a3e63d8dd518d109961f28cc2846b15bc77f41f398c6301a078c1f301e20c8c2aa42278cee26cc3b1421d8ae2050a0e7c1cf1c920ecc71441fd8992114407c41f585fe0bec0c48fb083df3e6c26f41ed97be0f9468840798cfa372a023c047048201e20f3c3b71929079600781cc83c3188431183ee83bb034429f80fa80f3057c03c41d9824a0ca20ebc01b1f09073e1d789468387055447341bf8e92181c650401f803e11820cac01f06c1047600f811c831f007c0e74159803e3ada0a5c01f1645) (ReplayFast.packedGroup 6 0xffc222856f06b1034630d80fb0ade11147f0803701d202ac04e804908ae0ffc06887050742059632385cb0b990566146864081f703ec055811d888a200207dc11d02b2398401b80e908fa179c10880ab01f6188c382853282b318b401b411d806e03a4055811d0a9206442078159090e398a0accf790e261c1c108853282ab05f4554411d806e03a4055816b027611142a480fb019e115c207822907fe154c73080d38872018c15140d18e2201140318a731e92183205ac24b04a2373a029c47d0bcd00de01b8cc280670344029816505a200cc22b4037815602d422784570822031401b80b5089e3efc0748473051a0b0406480d30d263384082c47d058903262b78ff30a7e09aa01bc0b5006e113c05cc0ab100100de2ef828d058202d407480ab099211f47df80fb1a161bd42f380b907fe03242278ccf006e0412064cccd0872047205ac62b00f602ac0628cd50c56055411e828d058202d401f8cbb0e2e1ebc21e80ab0316111407480d908fa0d3c22b83ff0652047c0938159097e132c266826b01a61a1c49f85010a06069c289848b097229bc0648b7f146a28e451b84db14820d2c165426b888a15bc7f0881f1e1505667df847d088a15bc7c886f501f20fec3d082ad1d79055605a80f18ade111413f40d3888a15bc06985b505423af42178fac816b18ac07480b519aa03c465d87130e5210f408e8c851cb23d7c651411d80b6320c65c8155194103c605580fa816b03a4315816b027602ac07d80cf047a335421e85bd0e261c543c684bf07923efc114855305a61414667409d84b22002009c569046609ac009809d0e2602d2074c0f1055e0564074807b023a02ac06e80c5051a0564274856f0af21664081898102da083c42c8853003217243d98514855f04746b280e900760e42074c0f1088a04740748d0b08223efc61d856f07fe1da43828bef10d62f2a074c11d088a03a45bb8bee81d303a408e80f1088a15bc13f8fbf16ee30040ae8c3b055e30f208ec0f1023a180c22d84450ade342c7df83ff18e60e845398d6c87431c143bf83a1114d116e301811d0c9e03c4301811d1a160ffc7df815900f6049423b845a8c07047432586028c530ffc03e80c48c0731cc08e803f072303c42b7844504fe3efc22b83ff088a15bc0ec831f107e30e46d7411d81e204741c88603008a05646858fbf08222fc47a08be48c07342c2088bc086b30d643b4822b0efe0ae475e43918722047407884450ade09fc5bb8bf30fee2f921c8cc73023b03c42b780ab072205646858fbf07fe10443148c0302a205cc08180c5179a180c4c08c3502da0c9c08e46299a1610441ff81590ade02ac0818277018a2f0c4c0815102e605b4557811c872303c4222856f01d20e441edcfbf08ae09fc2088c030fee31121c8c0e901e211142b7845707fe05743b48d6281d303a42228fbf08ae10445e640e981e211142b7845704fe10445e780e9178503c60788d650c720e4432783da8c47113c3148d0b0856188a327c05b1a160ffc167463f9bd60c7a31cc0f119850f6e0788d65072203c47338445007618fa078c0f11aee03c41c883db00b63efc0bb82ce87b703c466e4177880239fa078c39100f602ac0bb8c730722192c07841778c5a0312078c63907223efc2748599199a100421c803f024a0c7c48e86fd0df605dc3c087110f120f6c1ec8e97170e0b4c29580f088ef113c20080eb08ee1bea31cc3910c72192e03d80ab018a152622285488c8302ac0624639872218e43208fbf18dd190632086459f7e332a320c445007e18fe22b83ff03b118e61c88c7319aa18de200803f03b10e4630d8c3f0c36314c30d8fbf0c560e44623866118450e461c8862b0c3630bc31ac0ab0c630cfc03e43918c56186c1c8862b0c3630bc316c445015615262a4807c8c57186c5e84629888a0cfc38f462387fe1da230fc17d1c11186e2228b76854f09fc0b482a681d3032c0a880e88c3337443fb8d7c8c2338fc3fb8d948bbf030c5e8454d84760f1229fc5eb0c8a376a28fc4450ade0c762ef831d005903967cb80e501f1126e2b4823f110d11de38f842b14e50e466118391189909a6222869304d10e86206822b074109fe05084cf01f103ee07d819080ff09fc03f442f8c22147c2a64293811e262414989a687f7177c18e8f8085c7177c350822905ee205a024c4cf014203e41718048874314a475e4335899e059c43983fb0a7e1df410742959b8239cc3fb8e8a8527047c0d3811a84ff05740a88c868323111424d40fb888a133c54380fb112e0a520c4c7550531046e4c88a3b034226b207dc445099e059c0688dd510e614fc07d8191066a0bfc23b40b9889e02e43bd811b03120e8413f842f05250a5622280a105290416082868488b72f3463f883f18dd09a6134881908561e3c22d850c820b15dc0824295852a11de26780a108ee2ad208bcd75022e379a203c97502990096220840700de009230bc15302ba34aa30acd59000235122f0c4430bc1184e71980011be1123e1288346822f000c72a4001887e09e408b823f000a0004247460f82ba2fd2306cc451e823012288cd530a22351a1b2c36500822fba301c277183d18062b28ee4801b10fc006452782ca149a073c24d01cd04ce0ad8132866f144c3004229885608a208ec0a1066d00a6014811c80cb057c03240e78082))) (q (ReplayFast.packedGroup 6 0x1c1c56289e901321c1c4f48ac50b5e2b147e68dc48133029c0a9816103ae3712006c43d006601ec04c824b06a605f47dd850f0eae1f4c08c815504e6170c06b842d16e2003430089f10bfe1c140f885191f5208343d5853482ab2b140748e0e8263019c74c892c823303a403b81190a2235a208cc3e500650266074807b01a62b1404c8e35098a0d342b28cf51c521c147d48fcd1b99034e03b83e51aa5026603b8ac5056d00ce08c80330aca034c0b28131087e0f840aa83c91b6a02640be8cbb15521c4c0a7876b097e033a0aac16501a60f8408c803300022b146c44033806605946dd83e101a700cc03b8d77023200040c8403381a600cc5628131023210fc03b84cf119a053c0aa8d7081a700cc1b68ac502ca04c408c80771a4e075469440a59b260f846a94033806602940988119087e01dc0698cbb02fa1c4c55487070f0206041f08161099e3efc30e84011abd06060198f470149034e01980a500ee0f846b840a582ca04c408c843f014a034c72a8b331b15034e01c805b02fa32ec5758aa90e2608ac0a786f10f02033c2158180814b19040b28077014a2d542558d30814b04c465d87130e0e1e04069403382b205940988039023201dc0198d9316a634bc255843f1b362cdc6c44033826200e408c843f006602940e8870504f21c4430f88f2806701dc05581a703c23594293842100650786098811907c201dc69f81d51a8d069e03b83e11aba08ec6a3419180ee352a0c0c5910a520f7c206846707fe1c720b2c1310232059412f870482cb0ff4098c16502623efc622416582ca04c403b8fbf17e105960c087f702c906060998131158a3efc61d4131826204cc0bfcac5187d04c608c8077026205fc0008be882ff01147a0816587c2301a098c13100ee313c5fb87f707c23022098c0ab018a05fc09887130e0e04cc05583e107d60592098c131187d05fe08c817f1ed63082099c07717e904c6031811900ee2b141b68bf317ce04c42fc8bea826301dc5628af915ee3d2438b870304b21cdc5fd839317d904660c880e9023202cc0d38e6b1c1e10f41f08dab13b6060438987290e9204c40998e731ca2076e3418460834f03a4743819101d20464059843d07c211f40be8aa90472053c3d38985032a1fdc6c88237047e08ec6c0829505be368208cc0e9158a02ce6bc80779f7e02ca010c385004201da08bc2fd08f617d205cc25901f502ce0d380b90166018c08c811703d60f946078c4502fa12c460f40b3834e046408b80b903b607ac1f281e1016639541268c1083c307ac1f2815d008202a41a3870d18221bbc19c41db8172076c26781691199076e08b843f04d6069c08c80b901660f9460241a78232045c05c805b03d6008c13480b31c35046607180b8822f02e407181190172057407481171cfa312c21e8154822f03a40ae804101b210e40318f41081611e40f5895b003602cc79f8db918a205bc0928e9502d2045a08cc3e5017309dc0f080b90186010408c8f4100c609dc0d38c01160e2c0c05080b3187a17840d682a11882000460e41ad88de1d920d3c11904ee01040d683ff063e07640d386fa835b046405c8277035a39b40008e0a835b115c211898102ba382c0208f6b0e261c1c054823b1c99046601b80b904ee39940618c3b1c0e09e40d640b981d209dc08c82a30172076c0ae8041015603ec72f84970e261c1c34d80a883b709cc0ed40b9888602e2151c11904ee057405582a301f63992151ca07015603ec7074119823209dc05582a301f638b2151c0ab00c602cc07d8e2e82331094264844301f2225c08c8b8b04ee02ac07d85b11c6a0a84309411984ee02ac15180fb0232076a151c277015638b420583e508f207ac6858c2b0506373c71b848f1c7509de05582a304ee0ab62218800854301e4792427790d61c1438882a304ee0f5401b82a11c7a38dc2fe8f86854309dc151886b0e0a1c4415042a390d61c1438882ad0cb60f5401b80ab054601f2156c86b0e0a1c441ea80370c6a0abc0618c4518960ab47c342af99760ac2156c279183d0a8e0618c551ed6410a150c3d5006e14c474b42839f221084400427784ee0f5401b85da84ef09dc43587050e223a5c1ea80371d0109de43587050e22125c3fc8b6f1d92307c709826f8822342a0d6c43f035a212a135c15d00820e32134c43f04f23ae478e4077932a0e1403b844883c303a473741cb880209da0d3c2e51ccd06460748c5482e7170c6174105848e1e72080c5c305360e24447403d841200f437f873b0396304a07dc3e5018903a6015803681a71a0c25e40379f7e00da068c40118a503266cb87f71c8102762088129009a11f47e48a01032600a4080404980c610e402283c90132092c3198fe30dda1a3438286050a5609bc3c4809303c240145a884590fa210c43df88870ece18f43dc4037813a2e6404e8e61013a186c07d8445006e03a4055804908e6342c31183ff0e0a031413480c908fa395c7ac81050a3a053c2928c428093027407d856f088a3f8407480ab0092200422b840f07fe034c2a985b905423af47d6830907f5027607d84450ade02ac04e82f30be60b042af828d0505027630d8037015602743148d0a813b034407d803701d215bc2228fe101560274024845707b60ffc1d087110e4e1d1c65d8e551b5e05cc0998e1281a303ec01b80d11a16) (q (ReplayFast.packedGroup 6 0x1dc00081bf199901de03b8022819316c41c140af8ae619ac2c940a5888210141fb407780ee02bc0008caf0192003413980a5082202bc074800101562ddc6858423050e1fe438c875701a62a6c07080d702221c945b6822b104a031c35d8a9e81c3044477f40d78ff21c643ab8001194e3d3c08882fb1cb9034e21180010b8a044477f8ce08193003400080c90b8a3efc6698111164e089a064c00d04e6029420880af01d200040558fbf1a1619141438c9d02fa3e1c519871903161d5c7a38f4f196d02d60518ccc80df01bc23e8129191602542ee8892816717c42ee853b035d029600080a517a102be05280ad8002177a052c00101d2337c0008111014a2cac113800102220bec2cb82570159029633b8683014a02b621f805b000232bc6508ce1197217141d8822f0551029634186770cd619f4074800102220db414682570afa16442b88b2d19c232e43fd85f51f3a16c4019814f06c1028e202802081331a242898acc80fb17b428384d30c9a03e203bc00119b901d60008cae80cf000467040619f7e32aa01bc5c516d100ce0008cd4804b15b413c8f6b0e261d2407040198002337a006c00101d2337a002ccc3000300940068061158a00040028033088602ac0fa84c9075a1bd401b80191ce100de264847301f22e64150402587c20182006c00500660cfc03a8067006e016c006843f015601f40128d9480eb019c160800500660184239803700720004221800d087e028426a85e1101a225c6858f2502de0ffc5548213029e047c16a81dc80cf00dc006843f04e607440008061048e2dbc0ed8e0080c3001401980771a16102c6b2800d00ee026405580050066342c1ff807700fa355a01bc00500ee2fd401b8005006602ac68583ff00fa001400685bf185d00de5628005187d00060008037000a00cc05580e300c230c43188c4080c302ac03b8005006600342cc8037000201841f0807500ce031203ac005006600040718e6c80cf01f41ff807502ed01860718bf71ab2019c6b340018002001401984c9019e053c02980e300c2094c05280a30c8e00e461940a58002001401984c9019e053c030825300a618ec3828d0b000a00cc07183ff080a02b41728e4a80c3001401980e3088602ac053870510023efc68583ff05ca107a012c1530049000601b800d00ee01840008d45000a00cc071800d0b3201dc0558d4700cf01f416e83ff004235b2030c005026500de006843f000a00cc055828d04e600dc12581d100ce038c030804506c9019e01b800d000a00cc26480638496033c37a814f0cb201260538e9f16e100de0068005006601dc01b8bf701c60f84620859d181100de03b8d77001a3b243898707000a00cc45380530b510036074800500660034013c4051a1500367408077001a00dc01c8f4100ee02ac01382dd1ad20f846d54027806e012403180271cdd018e01b80391e8201dc6ad83e11b31012603b8005006601242218063158a11cc5d08b9f1ce611f426483ad054234d473b801901f1018e0718d68809300dc00281cb006500de0028c54804f1004024824b0a1500160618004804b01141c64005800a01141ea803700ee009c012806300ce0d446a7804506a201dc35882431a75019e1ea803700ee356c69e81071a89018e012807704e9009601281db00ce00141ea8037014a018c740800500ce009c052806306de03b47f740a580ce009c00283d5006e02ac0578fef0e1a1c1437787110aaa3aec2d58e971d01019e0378027125a081c24a8067000a0f5401b8131004a10441dd85e9112617740ed825d1e45009e7df8027000a0f5401b80771af2355c04ccb6f1a95009e2088fcd000a02640138b6f014a091c7f786b10e0a1c4424b8d0b1c2502965b7859d1e3e361a013c3d5006e0c1c0528fef0e0a1c441ea80371c3218bc0138f791c3e3b6c6c840a587aa00dc33080a51a1639f204ccfcd000a01141ea80371c52026471e8dfb0872018c11d8f4102c2029479f8d991db6390a04cce29000a011421f80991be63d040b080631b0a3cfc0b7817d176a37d204ccb330009009604c81290166032431d8f99013202cc06480d304a2009400280451afa3d0430c8f6f0169034e31d812916c6279a064c0991e3e009400280451b2e03247a0857a804b02cc0128099025200145b7824b0b5216746c78b63011902ce2088025013204a400283d5006e02ac05982731fde1c3438287570e223aec4d180591916081414b819b033e0a1c4cc40b3800a104404c8f1f1a161842052cfef0e0a1c441ea80370c5e3e1c2bf8e3c804b0094002804507aa00dc7408e4706a2388a012c00507aa00dc04c8f6f004a0f5401b8e870fee36f204ccfbf000a0f5401b80770132011403b80b3014a2dbc022807700c613646a640b387aa00dc05940a59ade2cfc5a0859e813318546ad400587ca104404c80051a1610a204cc0e900ee003420880e9000a342c735400d958a35e2002c00501a613a40068ac51c6601dc0be843d015602942628153070211f40ed82831c520e4c724400589d200cc006800500ee0f946b2400582fa03a421e80ab158a001473981db1ca2058478f847d1b560a0c2628381204e39da002cac502fa09cc24b87130e0e1ca43a480990ada12c41188223000a003c06b80a91ffa05840eb81db1bad026624b80990e25035e5628e6c8133) (ReplayFast.packedGroup 6 0x30c014800d000e0142006c00108ae030c014800d000e011c15d4007818600a403d804b0042115c68583e5000e0054012803a802b000421980970b32010c68b83c9002a209434183c3039e12bc72e85e315a605842c08fef09da1682021c5990085001e061802900f6012c010845708420c346858599001a001c26f84e308de014c02d83b70a262b1a02dc0011a45014e00083c307ba3e7c1b8849f150a120c514851304963492028c0011a1601ec02580210b323194021c3b70d12144c24440078002025c2cc8d0b001a209432c843b00f6012c010805300a2016c2b2804916e2221c0ae87c70f96001c3b38795097e0cdc02188db19d5016e0008d250d12144c57240518002092c12185a916762ce46898cf70cde0f9c02884750a79014e000865900a608c455f400d80f6012c006802080a700047f7870d0a1e1e5c77783371a49010e0008d130aca092c024888702ba054c0b0804319ce33bc683852719e500a60008d0b1a35003622b84211a16014c02d806700c2000422b842109be342c2198053029e0c342cc8097009e159412580a70e1a1c1428787d31d5e408c29485ff07ce01ac01484c1098a130c0068a8900ea2b7427c82cd111e2b942d28271073e14641f68ab916620cca03ac45f093e128c17682f90dca0c0c1de400d89d60032014c0010aca1e143b383c91a1900362b284570866408c21084df061a342c2cc84c1098a130c27784ed059a223c2d282710a3201d45168a45149600a41cf800d09460c0c14f4075831604f40b48167124e1b9418b84a315562adc159833280d724a456d876709de13ac5218ff515b1019e22b84211a16014c0a78061009e0126125804880c30004630405b8002196426e867b00a23184000814f00b60ebc2d4804909e633fa02dc00118b6396468385a90aca40ca029c4e309c2199c33d830d0b32014c02d80610332068c03389271f4e2b4c4cf84f1094a2b0a033ca3d132617942528a4b09e22912030cac70bca249c0358fdd0905016e00083af034a065c0d08c5b148e26843f0818b02260cd2029c67b0b32282402989ef00020ebc68440538bca249c27b8a1a809700842e1803b0096013e0008d1e8097000422b85c51a46011e000802518c100ee00081ec8067000468d40258cee0052010c0bf002500562118421089608ac07a401380023412006c47d05162a0c22b842109bd000600681590001003613780130065001603e80f880030004657801300023354006801501d2000426484430186028c7f48021000a2f44200863f18e6014c1f08cb9190602c4650400581c60012010c00101d202d2009c025004200ec009805b002a000456283e118fa32ec38b87af0356332409d8cb50162326a01dc0e900022b14663402181d2000466f80150792004c02d85651bba009400083e11905004e0128ac500260054074800107c200845e58bd517860f242b28fbf1fd23772010c02507c2000456280d909d2005407480ab0316030c1478ca9196613141e482d70e3608947964013804a2b14012801501d200041f0801317962f540108bc2802700941f0843d002a03a4000817d00760aac64383c9098a004c652403b804a04a42088a0102fa13a400a827313461c643e98c930aa624b401480fd002a170c1398001092e1c643ab892119710096074800119be005401280750b86000411280ab01d20a1c7c387190fa61fc401d84ff018a0004132403b89da2a6a012c0250186000402383ff17a200ec0ec4047808e009400080c31f7e3fa4056801500023d24092871301121ca439c8c63199a320c31b839d198632e40f5847907c6008c127852903c9011e074800119be000467085130d1200542e084e901d211a2012c00118e5008626284fe802b000400a8cdc80330bfc177812d0975005600c84cf1e8e005406180010042038c23c88cd1f22053c6708cb917a20d8466a40218032133c0508015051a00042be8021088617840d685ba80433efc0008ccd00320f8400a80c300022f440008cd5198618dc639401981d2006403b81bb002a0004023828d0afa00843a8836704b1008601083ff000200540238fbf00ee06ec055804b08da0094650404b800202ac1b784fa8043005406180e90156342c22b818b0842108c4c0804b08fa05b401084e308262094027404b802a115c2118981084202ac0618d0b031603a44c284df1f22053c412804b009f000411e806701ee3352025c00117aa336465e836119c5011e1018ac5081611e422b8121130a09640b64021800232f45ea8c77190e02f466c401581560ab4006801501d200040108cad02fa011c1e181cf1c92144c3448a3b1fee2b32023c077000202ac07d8ca9009605f400a8e29171619dc113828300c22004294846708fa112c634822b02be0b1c7bc871301121ce40274021801a005403b80010042395424b87130e92181c64c4021801a03a403b81bb000209041d78021008e336c2e280c7057a1d52023c00100422ca4006807701563efc1138283199614a4233847d0ff2011c6384021875e01dc120801501d206ec0be800101560a1c12e8595144e249c534401581d201dc00080ab01a603ec0ed8f47198e31dc643804b0042334400a81b11949008607480011e8e321c0ed8c77019601fc6598405004233642ca8ea281a700046578fbf01a5035e16d8c9e81a7)))) (q (q (ReplayFast.packedGroup 6 0x34e0078133185a306c7af8e2881a300a401a8bf707c200a401a8bf7184a003c6278bd1019a30240688e59158a30fc1aa8fee81a300a4604803517ee003c6278b17162a04cc6188bd1088e027c03c816b1fda065462c85d909a2409c61f873309ca1c1c2b08c14806f00a401b8c5280cb14bc5e84037984604cc62a817317a200d45fa8133185e01e427983af076e30dc7f68c56806b03b45e88041019a111c03c813302ba0344267810d1bc2138432c8c3f02d20f24054870d0e121c2c3bc87371bde3efc1ff8035078a00dc2958c2f161a2c446238c23186e10d41d7817906be16cc1a480df00c903465e880cd0cbe301a03cc0fb01da2f4423c804500f2034431987050f22034c23e8bf90aca03e408340fb81da2f4423c804500f2034431987050e4e07cc0698c5501f301e45e880d108f20114319870d0a1e2dc432c85c30eae3d0c61b8f4f184503465e88479187e00a4022879108ce03e406883d881f300a423e8bf717a21e1c38780cd1f162f42076c00f1899034e2338bd1005630fc7ea83ff1fc603360998029019a0c4461240cd826600a411f82311861003e5e88133006e0c6c00740b3830a1262007c07901c630fc023803b006e145c386850f001e027c58984c90206007c2b18575027e19642c285c708ca315a03cc133185d003e0998c2f18aa02cc01b8047001e1f3c3878fc70aa2301c4558bf4801f2c4458680370b86159427485850b0617fc06985d9180e029c38687050e161f4c3778727184613cc07d8bd3132e1ed4196832b076e0ed4005800f036a06cc10680790e7e1ef43ed82890aae131c2468171019a043a069c0370b8615942c2804701660d0409788ab17ea15440ae870d0dde308c27980fb17a6265c3da83b507560cc40d98741041902ce01b8c37075e0584053870d0eae31547718c2280f313cc1d583b504da15b41188aff0b4e105420c870d0e0a1bbc3938aa70f6a2a5c0078805026a05c439140578886061c34b850c806f314c014cc23026630bc02b812b185e048402b8037005202cc0768061088e2f5c0908bd515ea034c03c8bcf0716144c3448acd06862a3a076c0b300c2111c02b8af315ea034c6178121006e00a4115822f179202f45e08bd717aa2bd406980791e8e2f3c0108c06816730bc0908057006e13cc62a402980522f1460c855b182d015e0148677136602cc61f80231de6150c02b83f8816703b41ff802902322f1407683ff02322bcc33b89b3016611ac07c40b38cee26cc23580611792044c0598573027d03e633b84df08ce138c0a780ed07fe26cc2a6806103de044a014c047026231545e88047005237bc1ff84470cee26cc0998c2f013e036c61f812d04fe03e477f85d9099613345e98afd0a7104b621584e309be053c2388bd315f900a60998c2f008e04c401b812d005204f43418a4f0eee15cc2b8814115ea2bcc09f4141825a04cc09e8c2f1626308c0bd860f17a504f60dd8219179235cc19e8a5282670304023412d825a011a098c0c1024104b65e881610182048461785fb18a900de01b8c5682570edc62b40298052110c062809f01da048426480b1000a16242c584a10ba900de2e28c5480530484617802918ae31541db85c5122a0314223838b006e3132014cc57024204ac1158c2f078627cc12d804718aa04b45e78bc700522f12096cdef09ce08041ff84671fc630fa095c0470b160484617809f088e03e46f7834518ae20941db83bf025612cc41782ed05d209fc26d85d9031a0a4a095cbd5006e2f3a090cbd1008e30bc0c7809f0ade3f541ff840b187e048475e858f04563fbc3858737029619dc0e38c0718ae409c62641218a523cdc26785d8823319dc06d4113813e111c07c410793da301a07ec0790cee04fa07dc23104da0c3c0c44045808a00e461f40c98992110c44b8f5908be363203cc0790076110c26480f90192087207bc24b2082221a07ac55f0591032e06586c70d76299a076cdef0189036e06d822b1fde4094384842b0f060ae42c740e982d2073205bc4c91a160ffc81240a3805e06dc0958300807703a407180ed1f7e00ec0518d0b07fe017459582f305ce086c5c582f105ea40dc5cc8ba916b23c240a9865b00463cdc05b8b4481470a3405140ed817e00ea074c24501d2104420283ff01da2cac5cc804501ea1c2432387c32026053c1108b4e81eb0bcc173828d04360bc417a86ff0f061034294903717523ad47c9802316e62d12074cfd501d103b601580e881470b0406080a281d309145dc82f3051a0bc414285e900760a3417885ef0d4a0bcc17380bf043603b407a80e905222a742cd8a9881eb297452d859b14c503b65d682f305ce0a3401d80bf04360bd42f480f305e22cac5d490370a2637bc5de840b1732196c5a283e102762d640c6835702ea0242074cadf15ca168c54d40ab851a0ffc20580aa81c30e8c01640d3813e0182065ca590d5a295a063c5c100b502f605986eb077215040a140b58e4e09f2058c09f03f902b619284068003000467c40ab80020502051c001165d02860008cee80fb00046764077800233c203ac00119d101ae0008d0880cf000468140538002343a028c0011a31012e0008d20808f00045ef403d8002344201dc001166900a621d85c509090086344843b0a26115200ac03d0e11003639786750dde1c2c18a8fb8800f) (q (ReplayFast.packedGroup 6 0xa6a03dc07b011d01a603d807c801f01a400740358b8600d2021c6a70085030e0748134818303a41fd40bf81d20a9a01ec0a50079028e15f80a2817b00ec09f405185ee0142006c23f001902ce0748dda812b029407b406181d20182046c03b044d02162c381088107110c059406f80de339203bc443112d01d60748fe080db148c6c640338a42151a00ec095020e02ac01f840100be02fc37e878b0106021408f8127024601cc102801d07c202ac2008205003a11f404b805f079200cc08984e109be158c0a7816b0cb237e423186471e6e0434302870d0e0a1de409e84910ba20fd43e6862103e21f143a2876f04160ea480540338992081400e80ab080201b429480331fc637e411581c1029e054c78880bc80db02ac2068f370f0e053c0b0870f01fe139c0868fef05a21a0c04640338156017c200803f0c0a034421a83f307e207c44ec879b0f7a146406487d101ea00442b5845c80571c9c3028032803b017c055840100ea031401580c10262404c6fc8f370e0a119c29486050e4e007426480c7006710d44f6827d07e2146c321845c803b01d405584e109be05b41bd83790d060074071806d00ed00ae02f80ab080200ac3c3870f0c8e3fbc0b0810d1e8e00cc071402b80d609fc2b184cf0156025c062840107921d64206861d0c0a1c1409e80c7092200ac2e880c2827b181402f843507e60fc43b385190986117205fc0ab0802041c38380bf00ea404c4bc80c0817f1e0438380ab080200fc1f080732026191c7f7840d029e05841158529021a1bac0de80bf00da02f2083c0950156196c03940ab81e602aa00cc107003104e62b280108197032c1d941098a42152a079c40b02150116022810880670114019400380060e92018c0450061038600180e0800303cc000411382260002059c0b30001015e02b8000816302c40004137808a0c8a09ac003063904ce001851e81cb000c0724131808a185a097c49d000104b6001838a825701141b9412985020002090c2350001047602281ce805b000c016411b808a2bea08ac0450bc5007e00f8000811b0114046410f831e0002086c0451c51042e6f78000820f000c0a5410380061192080c003133503f6415800081f701144f940f98006042a077c00301dd03de001890481eb01145c440ed9c06000205dc0bb000101c6038800081d3114c00040e3808a3562069c0451c8903460228e3e819b011472340c9808a3652063c0451aa903160228b3c818701146ad40c1808a34aa05fc0451b2d02f60228d7c817301141e140ab808a38c2053c04504c50286022825c813f0114133409d808a37da04ac0451c71023e022821a80d301a4000407d808a086203bc0451a7901d60228c6880e70114657406f889a0002035c4470001019e039800080a30e541cc8051096d019602282eb104501862f585771bb5017602282608093000c12d80bc8053092c75785c3009209b44cb80291e9e17fc45982d880b7000412586470e161cdc38687570a1e1c141e4809708763abc2e18049038a1d9c295852d093a13041d781e6800b0004001844709920012006c15b064e003409b405388761a242898f888023054c00840518aea03d2027c2ed1e19013600186a50c9a0ad2010c14d0042051a025c3cf07a2012c36386bf159d012e1e88ad10d9a2bb2023c3cd07a501160608000807b2eac5a4865b173500de66a8e671cf2196c6b84033859e08fc0fb402b8006000426a805d030611444ee81030f5a1f7c08a85750f6203a4064402186d23c3a00cc001000602c42b88451054a132444b803b01f9004e00080bf001d000e04f800180c200040098003158a030c010800e8027000c23e80130506013a009c051055a0314001804d08220274037892c80030004028804a8003018400183e108fa2b142cc856500023fb42f38461018e175c32c8013001e0114443824b003200867df80368027000c230868108fa179c7f6804d0252025404e400180c2000c1f0847d158a000400986590dea34d42738421097e053c5bb8565012e011401087050056014c00880a0805715941e48767087600ca009c06100060f8456280130f9e1c3c7f785328043229c007401380062b145b88fbf008e004a00cc18b00fa019c0a48e48800f0a4c047811b034606944c7400380b600ac003800f00b6102c00c805b00c200e420581eb0076012c01e807500460494001806b01720574019804f004215941ce801100ed016e03280a680430574025804f0066016c28980210d12153c03b806b02d23d0c4128a0e814f0314003c61b0822001c02540659f7e0192028c061023a02ac7ea403d80a2038c01e405180c20144137800e80a33efc03a865b00a100460088ee880f3108421582e2804b009422b406580c2011e061800f006f014416e803c806b159407b40298f7a1ffc2e1856502020a6c14c84372041003e023803517ea05fc0688133006e306c03c80291fda309c2e38bd1001e3084066844709a23fbc5fe870d04fe3cc428785631696302a01bc133185e01e40148fed02d600dc223809f001e01942a284031f3a0c72032cbd101a201e40148fed001e30fc0228065189a315c01184d11e62301a014c447013e01e413d80e5026600a41318bd101a203342ec8c07014e1c3438286ef0ef21c9c0698c23186e037e19381c3114604e432c897d0839) (ReplayFast.packedGroup 6 0x191c38486ff0e0a1e24386877904963efc012847d01b236fc5dd903d1d061d347f18f3700be035407580230a5200ac102811f200e3a2475682c31a6a04748268e5c804b3efc00083e100420f2401a80970c8e1c14012856500c612fc2648785120e1d9a012c00107c200847df80350c8e1c14393870d0ef21bbc125847d00160bf409d803b004a132403b8d351eb2095404781011cb636f405380df1c450096009800107c200847df80350c8e1c243c18705012e04ec23e80d9007e0f2401e8db11b6a2d5c2008ed51e6e14ac012403d8026191c38487830e0a1e2401f803d1722394c0208e54807b004c32387090f061c143c4870d0ef200fc6a1803d1d023a1c020c05f08023b540158f36807b004c32387050e4e1c343bc86ef0496002c035803f07923f5405383ff01ca3f8c79b80df0c0a14ac70a80411c3500d609d83e100760f246418ccd165a32e401a8cdf0206328466a8569064e10d423f4035827632e41f08c830b861d4c6504021802600fc00e8405004e3f540688073019204e4066400180260004004cfbf0039000601d806b00b6133c13f8065073a11ec010800900ce029400084d7012a148c2d6855d00da045c3fd80fd05d61374037864d02361b7a010c01300ca016c267847b073a01ac13f8563007600fc02f8401004231cc5968cb9024a3cd41d782490dfa1c043e487750f021cdc76a846709be19642c2835f06b6170c0568bb719bd0086009840100be11ec01d803f07aa0f2404b8647007a196c2318f371bf200d4382852b1af200941e08d708013002c035827f07aa133c23d803300260e742c68e53199a35b41d780090c8e0494011870b0e6e06a40b7804d002601ac66686470e121c8437f8125099e00fc1679025010e016410280bb1b3e0082032c0131f7e038a02dc05b18e63384029c013024a00fc1e48c8300ca333407586fd01121ca46248c6308ce014c66a4065880a009c7ea8cd50836337a02dc05b1a6635ec00986470e121e0c3828789007e2d0c0328d6d00be100476a8f370056119c0298d7080cb10140138fd51ae204e46bc405b8026191c3848721024a196c5d380651b62009c6da84051faa2d6c6de856500b50196009865b0c8e1c24390824b007e197c62484671f7e3a0c73c80539a6a41447ac40258c0a1e240098435027a009432440499b4e318c73340418f12026c009805f086a27b404983f1004b159c22e401982a6412c81340179c3e389c2688d90802b34a46a480531aa1002e079800b1986005c005801302160ffc7df801d00321a0c2308f47002a00941048c7319c2049404680870a521bf43948739045a035a012c0230016005c08882fa802b1a9c00b8683021600542ea8025095a012a00ac6a7003201ac00b86831f7e0104096810b0026002c01d80150c4a12b4305874b09be0cbc065846b026d0056353801900d6005c3418fbf008204b4085800b0026012c03283190222335409b85130289002e00b868300161a9c7df8019002a01060998fa0802b005c7a3868308c203cc08583ff01b6037400c800b0d4e01ac0968b9b002a012c45b83710eee164c05785710179005600b868302160ffc06d801901e6002c5cd86a700d604b40098015007612b427384df0baa1ddc235874b01f6370c0654025802e1a0c2c78597085603ec27140158156005c34180148017005c341800b0156005605a810a8017002c0798e0b004a0054009402582320ffc0124015802e1a0c7df903d01b5002e009800b002a3a4401d80170d0615bc0878fa100ea11ac2948dc31022008a00ac23102160ffc08c80130072005c1ce803b01e61a0c7378da71f4204840a9852900460054054400b802e002c020810b07fe04640ed80f31ac90106118800b0ada09b407980170d0601c402480411d12395c05b8d6a80e33d1c00b4049807603cc035801716be34e46d680490b6e360a020c013007215b4008400b846201040ae80a90e1a1c2437786ff0f6a002c0098f35009b0ffc0854017803201c402680a10216005c25683630c16175200bc01302160ffc02680b901e601c40258e891f7e005a050c2ef007601c405080e70eed0286177803b03de044a026c03b00d601c407886dd09fa01347d68121014103c603880f301e2042c01d89b308d6173a078c12b0142182c10f40e788d6028205ac3ff01b501c6073807100263efc00e810b07fe19dc05c80190cb2047407880f70a262b1c2e280b50ade162c1838a76816b01ac089827f016903de02f8e55048e058408285f70e1a35c43bc83e106b6386c1938db481e319dc08e80e700e2004c7df801d017200640798e790a262b1c2e28e611d0213440788db081cf01c400c8677023a039c2898cd481cf01c40098fbf003a19dc05c8ac70b8a337c08780f1016b136c20489ea80e3042c1ff801900263efc07986771d12005e6708e5d022a005c08a8e5d1ce235ec7f783e102c21c146df8de30169005e2fb805f1d0500260b185250e121c8437f870d0e7a0b1c10480090392039c1eb8c12801f01c40078fb5002e0c4c03d40f581e601ac26f811309c203e43048685010a0dec1f440e3a07a031a069c4c903fd031e6bd8ce11f263a0a028c051072e04a204ec0c7013a3ef406380d3013b092c11f809c818f3374650823300e503160fd832100f5023e19d893f13b901f62e1826d0466))) (q (q (ReplayFast.packedGroup 5 0x2c406081b901c2000c016855901da0ba403d8f5080433efc08580e900021a9c0098021009612b40c98d3509be038400184cd00f208a407680c51ea1008607480010d4e0dc4028820f0059001e006800b013a03cc01180071e861184010800d000e118401180010d4e009407d8028804b00342308f4302160ffc005809d0002139c23384ad1fc622dc0128c8280533efc07980010026011c2898036800f0034011800b021600ec00086a706f600c41df8625096620bc05f804f000d008e01d80b1099201dc00f80d3092615d41c780bc8043330c6d38d650cbe399a006c0130012002c05380010d4e02e404e800d14ee29ec36486c30d6e29f453f8537150100361db800181e601ac009800101560084011800d005235946618e67024a057404b88bb04961c14385865f0e6e369c1ce827f1c9a158c1d784b5035213bc27a876707963efc730402981e60004738400d8046008407980011ce20f84079813b1986399c6d38e4d098a05d40068e0a804300840798001001600a401a802b1ce900d607980b109921bd404280cf08fa179c03b80830016015c05180a7001e03ba015c4c900521bd42398077007603cc00080ab1ce2330c08080631cdd00a62648077016213a401d80f30026000405580231ce2330c23d88bb07821c34737850f0eae1f4c3778e0b1aca0574014402381e600040058e6c804303cc000800b1cda008407980130002008c72680350156370c45d87090dfe00ac0098125067e021a01ac00b002600040798217004639340558dc3005600d401e8cc9191a0d74660839d010231f201ec00b000203cc0118e4d042e00ac01a8e71002602ac45d87050e4e03cc1ce8048806b03cc000800b198a39d4734839d0cbe36a2015c0f3000239c409d8d648047004c034800b01e60f1c0558dc30682084404f8a5102163efc1ff8023198a078c73140238156370c1ae81e31cc100860798cc3000300f401a800b0002008401a802b007a000401f839d06fe008a01fc03500020c2c65c815f18e500f601a8013021610141ff80c6806b00041f0803519c2054c6df403587c204ec204402b8002054c012c15118e5008e0298c72804300841ce82e1004500860ab8c7502a23212000cfbf000200840118013001600ac32d8d768047002c66e40218002002c0108cdd00260074005813b1cb203640bb86471bf23cdc38687050e1218143bc87890dfe350c012802b00be03ac0118e8d024613a424882148057002c73f40258e4e002c09d8e5907c200ec0228103004636cc70b8f5f1cf5008e3c483e101b2004c005805f1b7600ac742402180163a3a000c02519c2004c00083e10042) (ReplayFast.packedGroup 4 0x3d0c2308d3700fe405a007c013001a00e400380f3001600140018001001e39cc7358e0f0936196432e8e511e8600646d5400f81e6002c73680010026001c006800b013a15940ef865d0cb2229c3868757007203cc00283b700fa38246fe80111e863622006c00d000f000c000800b000d00360008005000633540218cde800b001400180010026002c013801d000f171c2e28e8c800b000c00086a70992110c0098027000a044c085801d094212a42538f9d1a6a03e400383bf082e1a7c1d382f705d201ec04883b7158e06744cf400786ea02e2001c0010d4e004c005809d001a042c7df801d000e000c03085d3004612b400783870cc60084240807901e9003e01d800b013a00042e98625017e1a9c0c9810b095a3efc03084df085602cc02a85dd07360cbc1be4003800e003401d80e900021a9c31380bf1d36000c007802d00a20fbc025400f8162132400f85750179000e313800700263efc00e800d007603cc07480f90d02000c05885751202021428487fb157a0dd41bc801b005e07a403480208007003434080e901f2001c0098fbf003a03cc00086a700160384001802d03a603b417b82e900f60084007803301850086005809d0002004c6e1808a800f3efc006803b01d20004353801300160174003862700420dec1bb85090aea)) (q (ReplayFast.packedGroup 3 0x1a9c0358005000604b4005809d002600340078fef0e1a1d5c3cb8011076e0a7400a86890a2602643698a8f01720dac1a08305155900560068007001e004400083b709e6002c04e8fef0e1a143c3cb80170cb21c2c39b87050f261d5c00286a7002638748188e551e86118400a81f9024a196c0978e12802f2dc4002800100160edc19b84f31c39004600580031d1a005c32c800500063a1c00083b7001a002c04e800f1fde1c2c39b84d10a26004200bc00d001602740078fef0e1a143c003806b000a000c00086a70b0a3d4c2b1827f002d004600086a700d60014001812d0016027400880b9014e109a008c0030026) (ReplayFast.packedGroup 0 0x4c00480070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23247 : (runProg 6 (evenMask 217) (s23247,get4 s23247 0) p23247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h70 h72 h80 h85 h104 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u104 (R u101 Z1933 101) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u108 (R u104 Z2472 104) 108) 110)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),(R Z5168 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,Z6769,Z1822,Z1822⟩,⟨(R u57 Z2952 57),(R (R (R Z7584 u52 52) u85 85) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z162 u8 8),Z4270,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1194,Z5463,Z1194,Z1194⟩,⟨(R u108 Z2158 108),(R Z6927 u70 70),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u110 Z3203 110),(R (R Z7792 u52 52) u116 116),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z509,Z4502,Z509,Z509⟩,⟨(R u91 Z1393 91),Z5989,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z7108,Z2406,Z2406⟩,Z3355⟩,⟨⟨Z739,Z4722,Z739,Z739⟩,⟨Z1552,Z6449,Z1552,Z1552⟩,⟨Z2771,Z7318,Z2771,Z2771⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4092,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,Z5194,Z1063,Z1063⟩,⟨(R u101 Z1895 101),(R Z6813 u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4322,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1230 72),(R Z5591 u112 112),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2251 108),(R (R (R (R Z6967 u52 52) u70 70) u85 85) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3260⟩,⟨⟨(R u16 Z566 16),Z4550,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1429 91),(R Z6038 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2519 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3415⟩,⟨⟨(R u16 Z789 16),(R (R Z5038 u112 112) u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1596 91),Z6564,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2821,Z7351,Z2821,Z2821⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4132,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,Z5266,Z1106,Z1106⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6845,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u57 Z3118 57),Z7679,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4372,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5725 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2287 37),(R Z6996 u70 70),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3277⟩,⟨⟨Z656,Z4632,Z656,Z656⟩,⟨Z1500,Z6199,Z1500,Z1500⟩,⟨Z2585,(R (R Z7211 u52 52) u116 116),Z2585,Z2585⟩,Z3509⟩,⟨⟨Z896,Z5087,Z896,Z896⟩,⟨(R Z1655 u80 80),(R Z6714 u70 70),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2861,Z7395,Z2861,Z2861⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4192,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z5401 u112 112),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u121 Z2100 121),(R (R (R Z6897 u52 52) u70 70) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3181 u46 46),(R (R Z7737 u52 52) u116 116),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z480,Z4452,Z480,Z480⟩,⟨(R u27 Z1367 27),(R (R Z5847 u112 112) u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R u110 (R Z2377 u102 102) 110) u112 112),(R (R (R Z7033 u52 52) u70 70) u116 116),(R (R u110 (R Z2377 u102 102) 110) u112 112),(R (R u110 (R Z2377 u102 102) 110) u112 112)⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u16 Z685 16),(R Z4668 u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1527,(R Z6349 u85 85),Z1527,Z1527⟩,⟨(R Z2645 u116 116),(R (R Z7244 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3569⟩,⟨⟨Z930,(R Z5134 u120 120),Z930,Z930⟩,⟨Z1752,Z6745,Z1752,Z1752⟩,⟨(R u121 Z2934 121),Z7528,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1001,(R (R Z5174 u112 112) u120 120),Z1001,Z1001⟩,⟨(R u108 Z1853 108),Z6776,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2973 121),(R Z7592 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4288 u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1198 u85 85),(R (R Z5490 u112 112) u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u110 Z2162 110),(R (R Z6946 u70 70) u85 85),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z3219,(R (R Z7845 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u27 Z518 27),Z4522,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),Z6009,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2430 u112 112),(R (R Z7124 u52 52) u116 116),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3375⟩,⟨⟨(R Z771 u80 80),Z4904,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1560 27),(R (R Z6477 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2786,(R Z7322 u85 85),Z2786,Z2786⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1068,Z5214,Z1068,Z1068⟩,⟨(R u101 Z1899 101),Z6819,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7639 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4328,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1238,Z5607,Z1238,Z1238⟩,⟨(R u108 Z2258 108),(R Z6972 u70 70),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3265⟩,⟨⟨(R u108 Z606 108),(R Z4575 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1456,(R Z6082 u70 70),Z1456,Z1456⟩,⟨Z2541,(R Z7175 u85 85),Z2541,Z2541⟩,Z3443⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5064,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1609 16),(R (R Z6586 u52 52) u116 116),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2829,Z7359,Z2829,Z2829⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,(R Z5297 u112 112),Z1110,Z1110⟩,⟨(R u101 Z1995 101),Z6853,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z3137 121),(R (R Z7684 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4400,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R Z5735 u112 112),Z1329,Z1329⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z7000 u70 70),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3281⟩,⟨⟨Z668,Z4642,Z668,Z668⟩,⟨Z1506,(R (R Z6220 u52 52) u116 116),Z1506,Z1506⟩,⟨(R Z2589 u116 116),(R Z7222 u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3519⟩,⟨⟨Z905,Z5093,Z905,Z905⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6720 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2883 u40 40),(R (R (R Z7497 u52 52) u85 85) u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4214,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z5420,Z1148,Z1148⟩,⟨Z2126,(R Z6905 u70 70),Z2126,Z2126⟩,⟨Z3188,Z7760,Z3188,Z3188⟩⟩,⟨⟨Z485,Z4462,Z485,Z485⟩,⟨(R u91 Z1379 91),(R Z5851 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R (R Z7049 u52 52) u116 116),Z2382,Z2382⟩,Z3319⟩,⟨⟨(R u110 Z707 110),Z4682,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1536,Z6381,Z1536,Z1536⟩,⟨(R u37 Z2710 37),Z7255,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3575⟩,⟨⟨Z934,Z5139,Z934,Z934⟩,⟨Z1762,(R Z6751 u85 85),Z1762,Z1762⟩,⟨(R u121 Z2938 121),(R (R Z7561 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4058,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1016,(R Z5179 u120 120),Z1016,Z1016⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6801,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u121 Z2977 121),(R Z7596 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4300 u120 120),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1208,(R Z5503 u120 120),Z1208,Z1208⟩,⟨(R Z2193 u44 44),(R Z6954 u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3239,(R (R Z7851 u52 52) u116 116),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z541 91),Z4532,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),(R (R Z6015 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2434,(R (R Z7133 u52 52) u116 116),Z2434,Z2434⟩,Z3382⟩,⟨⟨(R Z775 u80 80),(R Z4930 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1572 27),(R (R Z6517 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7330 u85 85),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,Z5224,Z1098,Z1098⟩,⟨(R (R u101 Z1904 101) u102 102),Z6826,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z3074 u52 52),(R (R Z7648 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z323 u8 8),Z4352,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1254,(R Z5656 u112 112),Z1254,Z1254⟩,⟨(R u108 Z2265 108),(R Z6979 u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3269⟩,⟨⟨Z628,(R Z4596 u112 112),Z628,Z628⟩,⟨Z1470,Z6133,Z1470,Z1470⟩,⟨(R Z2563 u52 52),Z7183,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3469⟩,⟨⟨(R u1 Z836 1),Z5070,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1621,(R (R Z6689 u52 52) u116 116),Z1621,Z1621⟩,⟨Z2850,(R (R Z7366 u52 52) u116 116),Z2850,Z2850⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5321,Z1114,Z1114⟩,⟨(R u101 Z1999 101),Z6876,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z3144 121),Z7695,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4416,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,(R Z5748 u120 120),Z1350,Z1350⟩,⟨(R u101 Z2313 101),(R Z7007 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3288⟩,⟨⟨(R u16 Z672 16),(R Z4650 u112 112),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1511,Z6245,Z1511,Z1511⟩,⟨(R Z2593 u116 116),(R Z7226 u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3538⟩,⟨⟨Z911,Z5100,Z911,Z911⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6727 u52 52) u70 70) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2918 57),Z7507,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4228 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1157,Z5440,Z1157,Z1157⟩,⟨(R u108 Z2145 108),(R Z6912 u70 70),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3195,(R (R Z7765 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z496,Z4472,Z496,Z496⟩,⟨(R u91 Z1383 91),Z5890,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,(R (R Z7064 u52 52) u116 116),Z2388,Z2388⟩,Z3331⟩,⟨⟨(R u16 Z725 16),Z4704,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1540,(R (R Z6388 u52 52) u116 116),Z1540,Z1540⟩,⟨(R u101 Z2732 101),(R (R Z7283 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3591⟩,⟨⟨(R u27 Z945 27),Z5145,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1787,Z6755,Z1787,Z1787⟩,⟨(R u121 Z2942 121),(R Z7568 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u116 116),(R Z5187 u120 120),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1881 37),Z6805,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2981 121),(R Z7603 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4308,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1224 u8 8),(R Z5567 u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2203 108),(R (R Z6960 u70 70) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3251⟩,⟨⟨(R u91 Z554 91),Z4542,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z6025,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R (R Z7141 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3388⟩,⟨⟨(R u16 Z781 16),(R Z4972 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1586 91),(R (R Z6554 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2806,Z7341,Z2806,Z2806⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4122,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z5259,Z1102,Z1102⟩,⟨(R u37 Z1971 37),Z6836,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z3100 u116 116),(R (R Z7656 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u72 Z334 72),Z4360,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5689 u112 112) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R (R Z6988 u52 52) u70 70) u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3273⟩,⟨⟨Z643,Z4618,Z643,Z643⟩,⟨(R Z1495 u85 85),Z6158,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2573,Z7187,Z2573,Z2573⟩,Z3489⟩,⟨⟨(R u65 Z866 65),Z5078,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1636,(R (R Z6694 u52 52) u116 116),Z1636,Z1636⟩,⟨(R Z2855 u120 120),Z7390,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3776⟩⟩,⟨⟨⟨Z88,(R Z4174 u120 120),Z88,Z88⟩,⟨Z1136,Z5372,Z1136,Z1136⟩,⟨(R u57 Z2067 57),Z6882,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3158,(R (R Z7727 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z459,Z4428,Z459,Z459⟩,⟨Z1354,(R Z5764 u120 120),Z1354,Z1354⟩,⟨(R u101 Z2322 101),(R Z7029 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3297⟩,⟨⟨Z677,(R (R Z4660 u112 112) u120 120),Z677,Z677⟩,⟨Z1521,(R (R Z6278 u52 52) u116 116),Z1521,Z1521⟩,⟨Z2633,Z7235,Z2633,Z2633⟩,Z3563⟩,⟨⟨Z922,(R Z5120 u112 112),Z922,Z922⟩,⟨(R Z1734 u38 38),Z6731,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2930 121),Z7513,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3830⟩⟩,⟨⟨⟨Z139,Z4256,Z139,Z139⟩,⟨Z1164,Z5458,Z1164,Z1164⟩,⟨(R u110 (R u108 Z2154 108) 110),(R (R Z6919 u70 70) u85 85),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨Z3199,(R (R Z7787 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z504,(R Z4488 u112 112),Z504,Z504⟩,⟨(R u91 Z1388 91),Z5964,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2394,(R Z7096 u85 85),Z2394,Z2394⟩,Z3341⟩,⟨⟨(R u16 Z731 16),(R Z4714 u120 120),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1545,(R (R (R Z6433 u52 52) u85 85) u116 116),Z1545,Z1545⟩,⟨Z2753,(R (R Z7288 u52 52) u116 116),Z2753,Z2753⟩,Z3603⟩,⟨⟨(R u91 Z970 91),Z5159,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1813,Z6762,Z1813,Z1813⟩,⟨(R u57 Z2948 57),(R Z7575 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z5169,Z985,Z985⟩,⟨(R u108 Z1846 108),Z6770,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2953 57),(R Z7585 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z163 u8 8),Z4272,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1195 u85 85),(R Z5481 u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2159 108),(R (R (R Z6928 u52 52) u70 70) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u110 Z3204 110),(R (R Z7793 u52 52) u116 116),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z510,Z4512,Z510,Z510⟩,⟨Z1394,Z5990,Z1394,Z1394⟩,⟨Z2408,Z7113,Z2408,Z2408⟩,Z3359⟩,⟨⟨Z765,Z4724,Z765,Z765⟩,⟨Z1553,Z6454,Z1553,Z1553⟩,⟨(R Z2776 u38 38),Z7319,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4094 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,Z5197,Z1065,Z1065⟩,⟨(R u101 Z1896 101),(R (R (R Z6814 u52 52) u85 85) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4323,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1232,Z5595,Z1232,Z1232⟩,⟨(R u108 Z2252 108),(R (R Z6968 u70 70) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3262⟩,⟨⟨(R u16 Z570 16),Z4552,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1430 91),(R Z6040 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2525 121),(R (R Z7169 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3425⟩,⟨⟨(R u16 Z790 16),(R Z5039 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1597 91),Z6566,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2824,Z7353,Z2824,Z2824⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4134,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R Z5273 u120 120),Z1107,Z1107⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6847,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z3123 57),Z7680,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4376,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1307,(R Z5728 u120 120),Z1307,Z1307⟩,⟨(R u37 Z2290 37),(R (R (R Z6997 u52 52) u70 70) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3278⟩,⟨⟨Z660,(R Z4634 u120 120),Z660,Z660⟩,⟨Z1501,(R (R Z6217 u52 52) u116 116),Z1501,Z1501⟩,⟨Z2586,Z7212,Z2586,Z2586⟩,Z3512⟩,⟨⟨Z898,Z5088,Z898,Z898⟩,⟨(R Z1656 u80 80),(R Z6715 u70 70),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2863,(R Z7489 u85 85),Z2863,Z2863⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4202,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z5402 u112 112),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u121 Z2106 121),(R Z6898 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3183 u46 46),Z7738,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z481,(R Z4454 u120 120),Z481,Z481⟩,⟨(R u27 Z1368 27),(R (R Z5848 u112 112) u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R u110 (R Z2379 u102 102) 110) u112 112),(R Z7036 u70 70),(R (R u110 (R Z2379 u102 102) 110) u112 112),(R (R u110 (R Z2379 u102 102) 110) u112 112)⟩,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z688,(R Z4670 u112 112),Z688,Z688⟩,⟨Z1529,Z6353,Z1529,Z1529⟩,⟨Z2700,Z7245,Z2700,Z2700⟩,Z3570⟩,⟨⟨Z931,Z5135,Z931,Z931⟩,⟨(R Z1759 u102 102),Z6747,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2935 121),(R (R Z7535 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3890,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1011 u52 52),(R Z5175 u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6793 u85 85),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u121 Z2974 121),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z172 72),Z4292,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1200 u85 85),(R Z5491 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2170,(R Z6947 u70 70),Z2170,Z2170⟩,⟨Z3233,Z7846,Z3233,Z3233⟩⟩,⟨⟨(R u27 Z522 27),Z4524,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),Z6011,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2431 u112 112),Z7125,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3376⟩,⟨⟨(R Z772 u80 80),Z4910,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1565 27),(R (R Z6478 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2788,(R Z7327 u85 85),Z2788,Z2788⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4106 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z5215 u112 112),Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z6820,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7640,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z300,(R Z4342 u112 112),Z300,Z300⟩,⟨(R u72 Z1239 72),(R Z5628 u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2259 108),(R Z6973 u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3266⟩,⟨⟨(R u108 Z607 108),Z4584,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1461,(R (R (R Z6086 u52 52) u70 70) u116 116),Z1461,Z1461⟩,⟨Z2547,Z7176,Z2547,Z2547⟩,Z3445⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5065,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1614 16),(R (R Z6588 u52 52) u116 116),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2830,Z7360,Z2830,Z2830⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,(R Z5309 u120 120),Z1111,Z1111⟩,⟨(R u101 Z1996 101),Z6854,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z3138 121),Z7688,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4404,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1330,(R Z5736 u112 112),Z1330,Z1330⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z7004 u70 70),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3282⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨Z1507,Z6237,Z1507,Z1507⟩,⟨(R Z2590 u116 116),(R (R (R Z7223 u52 52) u85 85) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3521⟩,⟨⟨Z906,Z5096,Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6721 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z7498 u85 85),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4218,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1151,(R Z5424 u112 112),Z1151,Z1151⟩,⟨Z2137,(R Z6906 u70 70),Z2137,Z2137⟩,⟨(R u110 Z3192 110),Z7761,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z486,Z4464,Z486,Z486⟩,⟨(R u91 Z1380 91),(R Z5852 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2383,Z7052,Z2383,Z2383⟩,Z3321⟩,⟨⟨(R u110 Z716 110),Z4684,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1537,(R (R Z6385 u52 52) u116 116),Z1537,Z1537⟩,⟨(R u37 Z2714 37),Z7256,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3577⟩,⟨⟨Z935,(R Z5141 u112 112),Z935,Z935⟩,⟨(R Z1763 u102 102),Z6752,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2939 121),(R (R Z7562 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4060,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1026,Z5180,Z1026,Z1026⟩,⟨(R u37 Z1878 37),(R (R Z6802 u52 52) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2978 121),(R Z7600 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u72 Z186 72),Z4302,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1210,(R Z5505 u120 120),Z1210,Z1210⟩,⟨(R u108 Z2197 108),(R (R (R Z6955 u52 52) u70 70) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3245⟩,⟨⟨(R u91 Z544 91),Z4536,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),(R (R Z6016 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2445 16),Z7134,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3384⟩,⟨⟨Z776,(R Z4933 u120 120),Z776,Z776⟩,⟨(R u91 Z1580 91),(R (R Z6518 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7333,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1099,(R Z5231 u120 120),Z1099,Z1099⟩,⟨Z1958,Z6829,Z1958,Z1958⟩,⟨(R (R Z3076 u44 44) u52 52),Z7649,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4354 u120 120),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5659 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2269 108),(R Z6980 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3270⟩,⟨⟨Z639,(R Z4608 u120 120),Z639,Z639⟩,⟨Z1473,(R (R Z6153 u52 52) u116 116),Z1473,Z1473⟩,⟨(R Z2564 u52 52),(R (R Z7184 u52 52) u116 116),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3470⟩,⟨⟨(R u1 Z842 1),Z5072,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u16 Z1622 16),(R (R Z6690 u52 52) u116 116),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2852,Z7367,Z2852,Z2852⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4162 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R Z5323 u120 120),Z1115,Z1115⟩,⟨(R u101 Z2000 101),(R (R Z6878 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z3149 121),(R (R Z7701 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4420,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,(R Z5749 u120 120),Z1351,Z1351⟩,⟨(R u101 Z2316 101),(R Z7008 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3289⟩,⟨⟨(R u16 Z673 16),(R Z4652 u112 112),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1512,Z6256,Z1512,Z1512⟩,⟨Z2594,Z7228,Z2594,Z2594⟩,Z3545⟩,⟨⟨Z914,Z5103,Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6728 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2924 57),(R (R Z7508 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4234,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R Z5447 u112 112),Z1158,Z1158⟩,⟨(R u108 Z2147 108),(R (R (R Z6913 u52 52) u70 70) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u110 Z3196 110),Z7766,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z497,Z4474,Z497,Z497⟩,⟨(R u91 Z1384 91),(R Z5954 u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,Z7085,Z2389,Z2389⟩,Z3333⟩,⟨⟨(R u16 Z726 16),Z4708,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1541,(R Z6401 u85 85),Z1541,Z1541⟩,⟨(R u101 Z2734 101),Z7284,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3596⟩,⟨⟨(R u27 Z954 27),(R Z5150 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1788,Z6759,Z1788,Z1788⟩,⟨(R u121 Z2943 121),(R Z7569 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u116 116),(R Z5189 u120 120),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1885 37),(R Z6806 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2982 121),(R (R (R Z7623 u52 52) u85 85) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4312,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1225 u8 8),(R (R Z5568 u112 112) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2207,(R (R Z6961 u70 70) u85 85),Z2207,Z2207⟩,Z3257⟩,⟨⟨(R u91 Z557 91),Z4544,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z6027,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2493 57),(R (R Z7163 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3390⟩,⟨⟨(R u16 Z783 16),(R Z4984 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1590 91),(R (R Z6556 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2811,Z7343,Z2811,Z2811⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4126,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R Z5261 u112 112),Z1103,Z1103⟩,⟨(R u37 Z1972 37),Z6839,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z3106 57),Z7657,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z352,Z4362,Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5704 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z6989 u70 70),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3274⟩,⟨⟨Z644,(R Z4622 u112 112),Z644,Z644⟩,⟨Z1496,Z6160,Z1496,Z1496⟩,⟨Z2574,(R Z7202 u85 85),Z2574,Z2574⟩,Z3491⟩,⟨⟨Z883,Z5079,Z883,Z883⟩,⟨Z1647,(R (R Z6697 u52 52) u116 116),Z1647,Z1647⟩,⟨(R Z2856 u120 120),(R (R Z7392 u52 52) u116 116),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4176 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R Z5398 u112 112),Z1139,Z1139⟩,⟨(R u57 Z2070 57),(R Z6890 u70 70),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3167,(R (R Z7728 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z463,(R Z4442 u112 112),Z463,Z463⟩,⟨Z1355,(R (R Z5770 u112 112) u120 120),Z1355,Z1355⟩,⟨(R u110 Z2365 110),(R Z7030 u70 70),(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3303⟩,⟨⟨Z679,(R Z4662 u112 112),Z679,Z679⟩,⟨Z1524,(R (R Z6279 u52 52) u116 116),Z1524,Z1524⟩,⟨(R Z2641 u116 116),Z7236,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3564⟩,⟨⟨Z924,(R Z5123 u120 120),Z924,Z924⟩,⟨(R Z1735 u38 38),Z6737,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7518 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3833⟩⟩,⟨⟨⟨Z141,Z4260,Z141,Z141⟩,⟨Z1167,(R Z5460 u120 120),Z1167,Z1167⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z6920 u70 70),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u110 Z3200 110),Z7788,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z506,Z4496,Z506,Z506⟩,⟨(R u91 Z1389 91),Z5965,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2395,(R Z7097 u85 85),Z2395,Z2395⟩,Z3351⟩,⟨⟨(R u16 Z732 16),(R Z4716 u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1546,(R (R (R Z6435 u52 52) u85 85) u116 116),Z1546,Z1546⟩,⟨Z2764,(R (R Z7289 u52 52) u116 116),Z2764,Z2764⟩,Z3613⟩,⟨⟨(R u91 Z971 91),Z5162,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,Z6763,Z1814,Z1814⟩,⟨(R u57 Z2949 57),(R Z7576 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,Z5171,Z989,Z989⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6774,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u57 Z2954 57),(R Z7586 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z164 u8 8),Z4284,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1196 u85 85),Z5487,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u110 Z2160 110),(R Z6929 u70 70),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3206,(R (R Z7843 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z511,Z4514,Z511,Z511⟩,⟨(R u27 Z1396 27),Z5991,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,(R (R Z7114 u52 52) u116 116),Z2427,Z2427⟩,Z3372⟩,⟨⟨Z768,Z4726,Z768,Z768⟩,⟨(R u27 Z1554 27),Z6456,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2777 u38 38),(R Z7320 u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1066,(R Z5204 u120 120),Z1066,Z1066⟩,⟨(R u101 Z1897 101),(R Z6815 u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7629 u52 52) u85 85) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4324,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1233 72),(R Z5601 u112 112),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2253 108),(R (R Z6969 u70 70) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3263⟩,⟨⟨(R u16 Z576 16),(R Z4562 u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1447,(R Z6062 u70 70),Z1447,Z1447⟩,⟨(R u121 Z2529 121),Z7171,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3427⟩,⟨⟨(R u16 Z793 16),Z5061,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1598 91),Z6568,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2827,Z7357,Z2827,Z2827⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4136,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5288 u120 120),Z1108,Z1108⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6851,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z3132 121),(R (R Z7682 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),Z4380,(R (R u72 (R Z400 u70 70) 72) u80 80),(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨Z1318,(R Z5732 u112 112),Z1318,Z1318⟩,⟨(R u37 Z2291 37),(R Z6998 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3279⟩,⟨⟨Z665,(R Z4636 u120 120),Z665,Z665⟩,⟨Z1502,(R (R Z6218 u52 52) u116 116),Z1502,Z1502⟩,⟨Z2587,(R Z7215 u85 85),Z2587,Z2587⟩,Z3515⟩,⟨⟨Z901,Z5090,Z901,Z901⟩,⟨(R Z1657 u80 80),(R Z6717 u70 70),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2868,(R Z7491 u85 85),Z2868,Z2868⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4210,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5415,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2112,(R Z6900 u70 70),Z2112,Z2112⟩,⟨Z3186,Z7739,Z3186,Z3186⟩⟩,⟨⟨Z482,(R Z4456 u120 120),Z482,Z482⟩,⟨(R u27 Z1377 27),(R (R Z5849 u112 112) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z7042,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z703,(R Z4672 u112 112),Z703,Z703⟩,⟨Z1534,Z6362,Z1534,Z1534⟩,⟨(R u37 Z2703 37),(R (R Z7253 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3572⟩,⟨⟨Z932,Z5137,Z932,Z932⟩,⟨(R Z1760 u102 102),Z6748,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2936 121),(R (R Z7557 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3891,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1013 u52 52),(R Z5176 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u104 Z1857 104),Z6796,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2975 121),(R Z7594 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z175,Z4296,Z175,Z175⟩,⟨Z1201,(R Z5492 u112 112),Z1201,Z1201⟩,⟨Z2185,(R Z6949 u70 70),Z2185,Z2185⟩,⟨Z3234,(R (R Z7849 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u27 Z531 27),(R Z4526 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),(R (R Z6013 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2432 u112 112),Z7128,(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3378⟩,⟨⟨(R Z773 u80 80),(R Z4914 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1566 27),Z6494,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2797,(R (R (R Z7328 u52 52) u85 85) u116 116),Z2797,Z2797⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1096,(R Z5218 u120 120),Z1096,Z1096⟩,⟨(R u101 Z1902 101),Z6824,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3052,Z7643,Z3052,Z3052⟩⟩,⟨⟨(R Z321 u8 8),(R Z4344 u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u72 Z1241 72),(R Z5637 u112 112),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2263 108),(R Z6977 u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3267⟩,⟨⟨(R Z612 u80 80),Z4586,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1467,(R (R (R Z6088 u52 52) u70 70) u116 116),Z1467,Z1467⟩,⟨Z2558,Z7177,Z2558,Z2558⟩,Z3446⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5066 u112 112),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1618 16),(R (R Z6674 u52 52) u116 116),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2845,Z7361,Z2845,Z2845⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4148,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,Z5316,Z1112,Z1112⟩,⟨(R u101 Z1997 101),(R (R Z6874 u52 52) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3142 121),(R (R Z7693 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4406 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1331,(R Z5737 u112 112),Z1331,Z1331⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R (R Z7005 u52 52) u70 70) u116 116),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3283⟩,⟨⟨Z670,Z4646,Z670,Z670⟩,⟨Z1508,(R Z6241 u85 85),Z1508,Z1508⟩,⟨(R Z2591 u116 116),(R Z7224 u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3524⟩,⟨⟨Z908,(R Z5098 u120 120),Z908,Z908⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6722 u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2915 57),Z7502,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4224,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1152,(R Z5427 u120 120),Z1152,Z1152⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z6907 u70 70),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨Z3193,(R (R Z7763 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z488,Z4466,Z488,Z488⟩,⟨(R u91 Z1381 91),(R Z5869 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2385,Z7056,Z2385,Z2385⟩,Z3322⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4688,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1538,(R (R Z6386 u52 52) u116 116),Z1538,Z1538⟩,⟨(R u37 Z2716 37),(R (R Z7261 u52 52) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3578⟩,⟨⟨(R u27 Z938 27),Z5142,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1773,Z6753,Z1773,Z1773⟩,⟨(R u121 Z2940 121),(R (R Z7563 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4062,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,Z5181,Z1027,Z1027⟩,⟨(R u37 Z1879 37),Z6803,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2979 121),(R (R (R Z7601 u52 52) u85 85) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z191,Z4304,Z191,Z191⟩,⟨Z1219,Z5507,Z1219,Z1219⟩,⟨(R u108 Z2198 108),(R Z6956 u70 70),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3246⟩,⟨⟨(R u91 Z548 91),(R Z4538 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),Z6018,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u46 46),Z7135,(R (R (R Z2456 u40 40) u44 44) u46 46),(R (R (R Z2456 u40 40) u44 44) u46 46)⟩,Z3385⟩,⟨⟨(R u16 Z778 16),(R Z4945 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1584 91),(R (R Z6519 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2804 u102 102),(R (R Z7339 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4118,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z5236,Z1100,Z1100⟩,⟨(R u37 Z1969 37),Z6830,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7650,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z326,(R Z4356 u120 120),Z326,Z326⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5660,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6982 u70 70),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3271⟩,⟨⟨Z640,Z4610,Z640,Z640⟩,⟨Z1483,(R (R Z6154 u52 52) u116 116),Z1483,Z1483⟩,⟨(R Z2565 u52 52),Z7185,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3471⟩,⟨⟨(R u1 Z849 1),Z5073,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u16 Z1623 16),(R (R Z6691 u52 52) u116 116),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2853 u120 120),(R (R Z7388 u52 52) u116 116),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4164 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1132,(R Z5366 u112 112),Z1132,Z1132⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z6879 u52 52) u116 116),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u121 Z3150 121),(R (R Z7723 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4424,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1352,Z5750,Z1352,Z1352⟩,⟨(R u101 Z2317 101),(R (R (R Z7027 u52 52) u70 70) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3291⟩,⟨⟨(R u16 Z674 16),(R Z4656 u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1517,Z6276,Z1517,Z1517⟩,⟨(R Z2616 u52 52),Z7233,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3546⟩,⟨⟨Z918,Z5112,Z918,Z918⟩,⟨Z1712,(R Z6729 u70 70),Z1712,Z1712⟩,⟨(R u57 Z2925 57),Z7509,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4242,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,Z5451,Z1160,Z1160⟩,⟨(R u110 Z2148 110),(R Z6914 u70 70),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨Z3197,Z7767,Z3197,Z3197⟩⟩,⟨⟨Z499,Z4482,Z499,Z499⟩,⟨(R u91 Z1385 91),(R Z5956 u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2391,(R (R Z7091 u52 52) u116 116),Z2391,Z2391⟩,Z3337⟩,⟨⟨(R u16 Z728 16),(R Z4710 u120 120),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1542,(R Z6410 u85 85),Z1542,Z1542⟩,⟨(R u101 Z2738 101),Z7285,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3599⟩,⟨⟨(R u91 Z964 91),Z5151,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1789,(R (R Z6760 u52 52) u116 116),Z1789,Z1789⟩,⟨(R u121 Z2945 121),(R Z7573 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u116 116),Z5190,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6808 u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7624 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4316,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1227 u8 8),(R Z5571 u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2214,(R (R Z6962 u70 70) u85 85),Z2214,Z2214⟩,Z3258⟩,⟨⟨(R u91 Z558 91),Z4546,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),(R Z6030 u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2497 57),Z7164,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3403⟩,⟨⟨(R u16 Z784 16),(R Z5005 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1591 91),Z6558,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2813,(R (R Z7349 u52 52) u116 116),Z2813,Z2813⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,(R Z5264 u120 120),Z1104,Z1104⟩,⟨(R u37 Z1973 37),Z6843,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z3111 57),Z7658,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u72 Z385 72),Z4364,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5710 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6990 u70 70),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3275⟩,⟨⟨Z647,(R Z4624 u112 112),Z647,Z647⟩,⟨(R Z1498 u85 85),Z6185,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2577,Z7203,Z2577,Z2577⟩,Z3495⟩,⟨⟨Z887,(R Z5084 u120 120),Z887,Z887⟩,⟨(R Z1653 u80 80),(R (R Z6698 u52 52) u116 116),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2857 u120 120),(R (R Z7393 u52 52) u116 116),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4178,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1142 u70 70) u85 85),(R (R Z5399 u112 112) u120 120),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u57 Z2074 57),(R Z6891 u70 70),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3173,(R (R Z7729 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z471,(R Z4444 u112 112),Z471,Z471⟩,⟨Z1356,(R (R Z5819 u112 112) u120 120),Z1356,Z1356⟩,⟨(R u110 Z2374 110),(R (R (R Z7031 u52 52) u70 70) u116 116),(R u110 Z2374 110),(R u110 Z2374 110)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u16 Z682 16),(R Z4664 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1525,(R (R Z6280 u52 52) u116 116),Z1525,Z1525⟩,⟨(R Z2642 u116 116),Z7238,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3566⟩,⟨⟨Z927,Z5124,Z927,Z927⟩,⟨Z1736,Z6743,Z1736,Z1736⟩,⟨(R u121 Z2932 121),Z7519,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3835⟩⟩,⟨⟨⟨Z149,Z4264,Z149,Z149⟩,⟨Z1173,Z5461,Z1173,Z1173⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z6922 u70 70),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u110 Z3201 110),Z7789,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z507,(R Z4498 u120 120),Z507,Z507⟩,⟨(R u91 Z1391 91),(R Z5978 u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2398,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2398,Z2398⟩,Z3352⟩,⟨⟨(R u16 Z733 16),(R Z4718 u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1548,(R (R (R Z6436 u52 52) u85 85) u116 116),Z1548,Z1548⟩,⟨Z2766,Z7308,Z2766,Z2766⟩,Z3620⟩,⟨⟨(R u91 Z977 91),Z5164,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,(R Z6766 u85 85),Z1815,Z1815⟩,⟨(R u57 Z2950 57),(R Z7578 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z992,(R Z5172 u112 112),Z992,Z992⟩,⟨(R u104 Z1851 104),(R (R Z6775 u52 52) u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2956 57),(R Z7588 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4286 u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1197 u85 85),(R Z5488 u112 112),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u110 Z2161 110),(R Z6930 u70 70),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨Z3211,(R (R Z7844 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z515 27),Z4518,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1397 27),Z5992,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2429 u112 112),Z7118,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3373⟩,⟨⟨Z770,Z4728,Z770,Z770⟩,⟨(R u27 Z1558 27),Z6457,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2784,(R Z7321 u85 85),Z2784,Z2784⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,Z5208,Z1067,Z1067⟩,⟨(R u101 Z1898 101),(R Z6817 u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7632 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4326,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u72 Z1235 72),Z5605,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2257 108),(R (R Z6970 u70 70) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3264⟩,⟨⟨(R u16 Z582 16),Z4570,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1455,(R Z6066 u70 70),Z1455,Z1455⟩,⟨Z2537,Z7174,Z2537,Z2537⟩,Z3441⟩,⟨⟨(R u16 Z796 16),Z5062,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1606,(R (R Z6585 u52 52) u116 116),Z1606,Z1606⟩,⟨Z2828,(R (R Z7358 u52 52) u116 116),Z2828,Z2828⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,(R (R Z5294 u112 112) u120 120),Z1109,Z1109⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6852 u52 52) u116 116),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z3136 121),(R (R Z7683 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z406,Z4390,Z406,Z406⟩,⟨Z1324,(R (R Z5734 u112 112) u120 120),Z1324,Z1324⟩,⟨(R u37 Z2294 37),(R Z6999 u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3280⟩,⟨⟨Z666,Z4638,Z666,Z666⟩,⟨Z1505,(R (R Z6219 u52 52) u116 116),Z1505,Z1505⟩,⟨(R Z2588 u116 116),(R Z7217 u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3517⟩,⟨⟨Z904,Z5092,Z904,Z904⟩,⟨(R Z1658 u80 80),(R (R Z6718 u70 70) u85 85),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2874,(R Z7492 u85 85),Z2874,Z2874⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4212,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1147 u70 70),Z5417,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2117,(R (R Z6904 u70 70) u85 85),Z2117,Z2117⟩,⟨(R u110 Z3187 110),(R (R Z7759 u52 52) u116 116),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z484,Z4458,Z484,Z484⟩,⟨(R u91 Z1378 91),(R Z5850 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u110 (R Z2381 u102 102) 110) u112 112),Z7043,(R (R u110 (R Z2381 u102 102) 110) u112 112),(R (R u110 (R Z2381 u102 102) 110) u112 112)⟩,Z3317⟩,⟨⟨(R u110 Z704 110),(R Z4680 u120 120),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1535,Z6365,Z1535,Z1535⟩,⟨(R u37 Z2708 37),Z7254,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3574⟩,⟨⟨Z933,Z5138,Z933,Z933⟩,⟨(R Z1761 u102 102),Z6750,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2937 121),Z7559,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1014 u52 52),(R Z5177 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1859 108),Z6797,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2976 121),(R Z7595 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4298 u120 120),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1206,(R Z5493 u112 112),Z1206,Z1206⟩,⟨Z2188,(R Z6950 u70 70),Z2188,Z2188⟩,⟨Z3236,(R (R Z7850 u52 52) u116 116),Z3236,Z3236⟩⟩,⟨⟨Z534,(R Z4528 u112 112),Z534,Z534⟩,⟨(R u27 Z1403 27),(R (R Z6014 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2433 u112 112),Z7132,(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3380⟩,⟨⟨(R Z774 u80 80),Z4926,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1570 27),Z6496,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7329 u85 85),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1097,Z5221,Z1097,Z1097⟩,⟨(R u101 Z1903 101),(R (R Z6825 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7647,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z322 u8 8),Z4348,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u72 Z1244 72),(R Z5649 u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2264 108),(R (R (R Z6978 u52 52) u70 70) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3268⟩,⟨⟨Z618,(R Z4594 u112 112),Z618,Z618⟩,⟨Z1469,Z6130,Z1469,Z1469⟩,⟨Z2560,Z7178,Z2560,Z2560⟩,Z3447⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5069 u120 120),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1620 16),(R (R Z6676 u52 52) u116 116),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2847,Z7365,Z2847,Z2847⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4154,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,(R Z5320 u112 112),Z1113,Z1113⟩,⟨(R u101 Z1998 101),Z6875,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z3143 121),Z7694,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z429,(R Z4408 u120 120),Z429,Z429⟩,⟨Z1347,(R Z5747 u120 120),Z1347,Z1347⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z7006 u70 70),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3284⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨Z1509,(R Z6242 u85 85),Z1509,Z1509⟩,⟨Z2592,(R Z7225 u85 85),Z2592,Z2592⟩,Z3525⟩,⟨⟨Z909,Z5099,Z909,Z909⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6726 u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2916 57),Z7503,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4226 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R Z5436 u112 112),Z1154,Z1154⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6908 u70 70),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u110 Z3194 110),(R (R Z7764 u52 52) u116 116),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z491,Z4468,Z491,Z491⟩,⟨(R u91 Z1382 91),(R Z5870 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2386,Z7058,Z2386,Z2386⟩,Z3326⟩,⟨⟨Z724,(R Z4696 u120 120),Z724,Z724⟩,⟨Z1539,(R (R Z6387 u52 52) u116 116),Z1539,Z1539⟩,⟨(R u101 Z2729 101),Z7262,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3579⟩,⟨⟨(R u27 Z941 27),(R Z5144 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1786,Z6754,Z1786,Z1786⟩,⟨(R u121 Z2941 121),(R Z7567 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u116 116),Z5184,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1880 37),Z6804,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2980 121),(R Z7602 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4306,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1222 u8 8),(R Z5535 u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2201 108),(R (R Z6959 u70 70) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3247⟩,⟨⟨(R u91 Z550 91),(R Z4540 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),Z6020,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2488,Z7136,Z2488,Z2488⟩,Z3386⟩,⟨⟨(R u16 Z780 16),(R Z4959 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1585 91),Z6552,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7340,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3668⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,⟨Z1101,Z5247,Z1101,Z1101⟩,⟨(R u37 Z1970 37),(R (R Z6835 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u108 Z3094 108),Z7655,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u72 Z331 72),Z4358,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5683 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6983 u70 70),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3272⟩,⟨⟨Z642,Z4616,Z642,Z642⟩,⟨(R Z1494 u85 85),(R (R Z6155 u52 52) u116 116),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2567 u52 52),Z7186,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3472⟩,⟨⟨(R u65 Z859 65),Z5076,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1626 16),(R (R Z6693 u52 52) u116 116),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2854 u120 120),Z7389,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4172,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1134,Z5371,Z1134,Z1134⟩,⟨(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120),(R (R Z6880 u52 52) u116 116),(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120)⟩,⟨Z3155,Z7724,Z3155,Z3155⟩⟩,⟨⟨Z455,Z4426,Z455,Z455⟩,⟨Z1353,Z5751,Z1353,Z1353⟩,⟨(R u101 Z2320 101),(R Z7028 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3294⟩,⟨⟨Z676,(R (R Z4658 u112 112) u120 120),Z676,Z676⟩,⟨Z1518,(R (R Z6277 u52 52) u116 116),Z1518,Z1518⟩,⟨(R Z2618 u52 52),(R (R Z7234 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3550⟩,⟨⟨Z920,Z5114,Z920,Z920⟩,⟨Z1726,(R Z6730 u70 70),Z1726,Z1726⟩,⟨(R u57 Z2929 57),Z7512,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1162,(R Z5457 u112 112),Z1162,Z1162⟩,⟨(R u110 Z2150 110),(R Z6915 u70 70),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u110 Z3198 110),Z7768,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z501,(R Z4486 u112 112),Z501,Z501⟩,⟨(R u91 Z1387 91),Z5962,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,Z7092,Z2392,Z2392⟩,Z3339⟩,⟨⟨(R u16 Z729 16),(R Z4712 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1544,(R Z6413 u85 85),Z1544,Z1544⟩,⟨(R u101 Z2740 101),(R (R Z7287 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3602⟩,⟨⟨(R u91 Z967 91),(R Z5158 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1812,Z6761,Z1812,Z1812⟩,⟨Z2946,(R (R (R Z7574 u52 52) u85 85) u116 116),Z2946,Z2946⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z5191,Z1044,Z1044⟩,⟨(R u101 Z1894 101),(R Z6809 u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7625 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4320,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1229,(R Z5583 u120 120),Z1229,Z1229⟩,⟨Z2222,(R (R Z6966 u70 70) u85 85),Z2222,Z2222⟩,Z3259⟩,⟨⟨Z565,Z4548,Z565,Z565⟩,⟨(R u91 Z1428 91),(R Z6034 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),(R (R Z7167 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3413⟩,⟨⟨(R u16 Z787 16),(R Z5008 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1592 91),Z6562,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2815,Z7350,Z2815,Z2815⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z5265,Z1105,Z1105⟩,⟨(R u37 Z1974 37),(R (R Z6844 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z3112 57),(R (R Z7678 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4368,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5718 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,(R Z6992 u70 70),Z2276,Z2276⟩,Z3276⟩,⟨⟨Z654,Z4630,Z654,Z654⟩,⟨(R Z1499 u85 85),Z6197,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2584,Z7205,Z2584,Z2584⟩,Z3508⟩,⟨⟨Z894,Z5085,Z894,Z894⟩,⟨Z1654,(R (R Z6700 u52 52) u116 116),Z1654,Z1654⟩,⟨Z2858,(R (R Z7394 u52 52) u116 116),Z2858,Z2858⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4180,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1143 u85 85),(R Z5400 u112 112),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2093 121),(R Z6892 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3179 u46 46),Z7736,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z475,Z4448,Z475,Z475⟩,⟨Z1357,(R (R Z5843 u112 112) u120 120),Z1357,Z1357⟩,⟨(R (R u110 (R Z2376 u102 102) 110) u112 112),(R (R (R Z7032 u52 52) u70 70) u116 116),(R (R u110 (R Z2376 u102 102) 110) u112 112),(R (R u110 (R Z2376 u102 102) 110) u112 112)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u16 Z683 16),(R Z4666 u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1526,Z6292,Z1526,Z1526⟩,⟨(R Z2644 u116 116),Z7239,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3568⟩,⟨⟨Z929,Z5132,Z929,Z929⟩,⟨(R Z1737 u38 38),(R (R Z6744 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z7527 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3837⟩⟩,⟨⟨⟨Z161,Z4268,Z161,Z161⟩,⟨Z1183,Z5462,Z1183,Z1183⟩,⟨(R u108 Z2157 108),(R Z6923 u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3202,(R (R Z7791 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨Z508,(R Z4500 u120 120),Z508,Z508⟩,⟨(R u91 Z1392 91),Z5985,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,(R Z7104 u85 85),Z2401,Z2401⟩,Z3353⟩,⟨⟨(R u16 Z734 16),(R Z4720 u120 120),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1551,(R Z6447 u85 85),Z1551,Z1551⟩,⟨Z2768,(R (R Z7316 u52 52) u116 116),Z2768,Z2768⟩,Z3632⟩,⟨⟨(R u91 Z979 91),(R Z5165 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1818,Z6768,Z1818,Z1818⟩,⟨(R u57 Z2951 57),(R Z7579 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23247 ok23247)
