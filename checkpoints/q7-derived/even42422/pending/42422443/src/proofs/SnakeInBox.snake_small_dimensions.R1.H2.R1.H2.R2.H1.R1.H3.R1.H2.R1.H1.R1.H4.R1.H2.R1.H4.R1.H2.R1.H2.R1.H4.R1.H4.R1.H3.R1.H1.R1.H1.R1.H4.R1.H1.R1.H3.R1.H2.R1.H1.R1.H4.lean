import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s25371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212585435160) (lf 57349) (lf 57349)) (node (lf 8265006124671490523280) (lf 1135039058768003112) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125908377247941) (lf 7231916395095520575514) (lf 125908377247941) (lf 125908377247941)) (lf 2056403)) (node (node (lf 122891) (lf 1026927928699289640) (lf 122891) (lf 122891)) (node (lf 15704899746) (lf 16577052686) (lf 15704899746) (lf 15704899746)) (node (lf 1745093) (lf 129753378816036) (lf 1745093) (lf 1745093)) (lf 17249050869)) (node (node (lf 5838725143) (lf 1035945575126450262) (lf 5838725143) (lf 5838725143)) (node (lf 12416622757) (lf 6493947543058389352456) (lf 12416622757) (lf 12416622757)) (node (lf 8265145767599913156766) (lf 140752387571806) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260685)) (node (node (lf 52229017165851) (lf 8412724187497681911832) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953493661) (lf 96766418878476) (lf 12953493661) (lf 12953493661)) (lf 16040960235) (lf 3293515))) (node (node (node (lf 1335431) (lf 16107307075) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 1135043453861691436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12175328519692063621130) (lf 1062934181703188506) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16712114405)) (node (node (lf 9961593105864873598986) (lf 139651063988268) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702671) (lf 135800692457508) (lf 11879702671) (lf 11879702671)) (node (lf 16711868569) (lf 1071953475720052784) (lf 16711868569) (lf 16711868569)) (lf 141304358887615)) (node (node (lf 10330428900450345598984) (lf 131956831969382) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023609) (lf 792708305905909768) (lf 2023609) (lf 2023609)) (lf 12987084341976450596896) (lf 3326235)) (node (node (lf 87421577519247) (lf 837755296490553372) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 1071933684510752780) (lf 8523341883) (lf 8523341883)) (lf 13429788191944845590572) (lf 3162463))) (node (node (node (lf 13221568645) (lf 1116999920173121560) (lf 13221568645) (lf 13221568645)) (node (lf 6912598055) (lf 1135039061720793172) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 999887084515360800) (lf 1695823) (lf 1695823)) (lf 2023655)) (node (node (lf 88520417976457) (lf 1035935128759353396) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941189365801) (lf 974918) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967070931) (lf 1153029265336959044) (lf 14967070931) (lf 14967070931)) (lf 70926889590881)) (node (node (lf 12416393353) (lf 954848892573876252) (lf 12416393353) (lf 12416393353)) (node (lf 8120705081) (lf 8781650052977196253192) (lf 8120705081) (lf 8120705081)) (lf 59930162274341) (lf 3309873)) (node (node (lf 35736342749209) (lf 9150422815860589019164) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862583857) (lf 738668409583337486) (lf 70922862583857) (lf 70922862583857)) (lf 13503584176538449985582) (lf 3195245))) (node (node (node (lf 10134610055) (lf 878300893987373086) (lf 10134610055) (lf 10134610055)) (node (lf 10920724719606218145828) (lf 74774777298952) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5839167571) (lf 8191237164420267802660) (lf 5839167571) (lf 5839167571)) (lf 16980599003)) (node (node (lf 14161207443) (lf 1026927930309902400) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 140749501890640) (lf 132504104607889) (lf 132504104607889)) (node (lf 1567320846488993820) (lf 17180917830) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 141303956250849)) (node (node (lf 18143888236557) (lf 131955623592020) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414197357364863026) (lf 7231817308207136849932) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 1892455) (lf 3440955)) (node (node (lf 123708011454623) (lf 1080956280149180446) (lf 123708011454623) (lf 123708011454623)) (node (lf 17248559265) (lf 999877188910710798) (lf 17248559265) (lf 17248559265)) (lf 141303419363505) (lf 3449251)))) (node (node (node (node (lf 548869) (lf 13087408172) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 1135009369000722476) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 882790194058133530) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9224480056518695862450)) (node (node (lf 1206988890263601156) (lf 1135014319756378152) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 98416626106394) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672278) (lf 882802289357127728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2089087)) (node (node (lf 14429659287) (lf 1144031966183538774) (lf 14429659287) (lf 14429659287)) (node (lf 16443154597) (lf 84671522357256) (lf 16443154597) (lf 16443154597)) (lf 9371950412022486253726) (lf 3211535)) (node (node (lf 52231030431759) (lf 8264852999531353325596) (lf 52231030431759) (lf 52231030431759)) (node (lf 138551351525556) (lf 107761535320076) (lf 138551351525556) (lf 138551351525556)) (lf 16040943843) (lf 3260753))) (node (node (node (lf 1597603) (lf 139651064135806) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 1135039059975962682) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925325) (lf 129752707727386) (lf 1925325) (lf 1925325)) (lf 16980549845)) (node (node (lf 113811198828687) (lf 1008913530592428078) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155279) (lf 12013928496) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711950489) (lf 130853695766576) (lf 16711950489) (lf 16711950489)) (lf 9445881521099734106334)) (node (node (lf 88520954929289) (lf 136355549569144) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 882780299124572168) (lf 1564839) (lf 1564839)) (lf 17248821409) (lf 3277089)) (node (node (lf 122608365592731) (lf 1116978477548273692) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 129751768203276) (lf 12953575611) (lf 12953575611)) (lf 139104127590605) (lf 3375457))) (node (node (node (lf 1351813) (lf 107212853051420) (lf 1351813) (lf 1351813)) (node (lf 15503532199) (lf 1135039062526099552) (lf 15503532199) (lf 15503532199)) (node (lf 5436465167) (lf 1153009474127659040) (lf 5436465167) (lf 5436465167)) (lf 1693419988264583224)) (node (node (lf 720655664502898824) (lf 1144021519816441908) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369121227842879528) (lf 135805658841158) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16846119067) (lf 130855037943876) (lf 16846119067) (lf 16846119067)) (lf 141304359002353)) (node (node (lf 85232590831888008332066826) (lf 131951999713310) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 140746616209416) (lf 12953526453) (lf 12953526453)) (lf 130307497681061) (lf 3424565)) (node (node (lf 53328528777241) (lf 8412670146501176623132) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806492703664705568800) (lf 8191147080333092323342) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 132507192058031) (lf 3162479))) (node (node (node (lf 2751668233) (lf 963877533244899358) (lf 2751668233) (lf 2751668233)) (node (lf 92919941079177) (lf 1071955126732570632) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916691) (lf 90165322760228) (lf 14295916691) (lf 14295916691)) (lf 17114816699)) (node (node (lf 12147957893) (lf 1135014321366990912) (lf 12147957893) (lf 12147957893)) (node (lf 434227) (lf 16577822828) (lf 434227) (lf 434227)) (node (lf 69825498701855) (lf 14898937936) (lf 69825498701855) (lf 69825498701855)) (lf 9482770506747171700928)) (node (node (lf 10805813403) (lf 1117015862554853472) (lf 10805813403) (lf 10805813403)) (node (lf 1532059) (lf 720652911562194956) (lf 1532059) (lf 1532059)) (lf 13208400242012120989734) (lf 3350935)) (node (node (lf 106113677893777) (lf 8412580075608140677150) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933327044768) (lf 1152999578523009038) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1153054011731837104) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 107215269789760) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 1135023662652096556) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 8781532969282489057306) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121131093)) (node (node (lf 918820095555379332) (lf 105557613084716) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433647) (lf 98417028759584) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 8781532981377116962864) (lf 14430134423) (lf 14430134423)) (lf 115457138711704186634747966)) (node (node (lf 14429708439) (lf 1117015865977405536) (lf 14429708439) (lf 14429708439)) (node (lf 466967) (lf 87970057289736) (lf 466967) (lf 466967)) (lf 6510338081) (lf 3375385)) (node (node (lf 88521357615247) (lf 9371657643955939688476) (lf 88521357615247) (lf 88521357615247)) (node (lf 138551351476380) (lf 999876089399001100) (lf 138551351476380) (lf 138551351476380)) (lf 2056427) (lf 3391829))) (node (node (node (lf 2483101701) (lf 107212584615960) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682362613922) (lf 9298167925027583557696) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1794243) (lf 792721500045443104) (lf 1794243) (lf 1794243)) (lf 16443416757)) (node (node (lf 927837191354318991) (lf 1116999921649516590) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16040452263) (lf 135802840023108) (lf 16040452263) (lf 16040452263)) (node (lf 136353804877976) (lf 13153910852) (lf 136353804877976) (lf 136353804877976)) (lf 9408965512754617893054)) (node (node (lf 12416458905) (lf 1144050657881211000) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 74772159971336) (lf 2023575) (lf 2023575)) (lf 7181492323) (lf 3309861)) (node (node (lf 8191075032088930599054) (lf 7822203199355556839452) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 6051225688587089690638) (lf 12819325103) (lf 12819325103)) (lf 1135039063399416012) (lf 3424613))) (node (node (node (lf 1006706695) (lf 954870333855924252) (lf 1006706695) (lf 1006706695)) (node (lf 15503581351) (lf 9372081019704308629600) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 130852622024736) (lf 7449862223) (lf 7449862223)) (lf 1153058410315284664)) (node (node (lf 792721505079361672) (lf 1026927929907249210) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318524493969) (lf 122053777408080) (lf 97318524493969) (lf 97318524493969)) (node (lf 8389402709) (lf 129749620490310) (lf 8389402709) (lf 8389402709)) (lf 141304358969537)) (node (node (lf 102815008792731) (lf 16107307052) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 7231763265011608305676) (lf 12953526441) (lf 12953526441)) (lf 130307497435301) (lf 3359031)) (node (node (lf 10625756967207516225564) (lf 1080987066340999196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575601) (lf 107761669537806) (lf 12953575601) (lf 12953575601)) (lf 9372026984762366017742) (lf 3359091))) (node (node (node (lf 92919001391241) (lf 1116999920575774750) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168319113) (lf 135799081844748) (lf 101716168319113) (lf 101716168319113)) (node (lf 8043744303020015894674) (lf 1071946878650204196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615725)) (node (node (lf 954848893111255172) (lf 1026937276360065108) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1532083) (lf 6493884492663606050824) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424664186958) (lf 15838576720) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9482761497348356702400)) (node (node (lf 10537361549) (lf 138554572406908) (lf 10537361549) (lf 10537361549)) (node (lf 16845889723) (lf 738667309400621068) (lf 16845889723) (lf 16845889723)) (lf 135255904018598) (lf 3522881)) (node (node (lf 123705863905425) (lf 1135039058096914462) (lf 123705863905425) (lf 123705863905425)) (node (lf 680003) (lf 130851414065166) (lf 680003) (lf 680003)) (lf 111830139851395718072385586) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 123158389719136) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1117019159478976556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436383241) (lf 1071941381092065306) (lf 5436383241) (lf 5436383241)) (lf 8389566517)) (node (node (lf 1171471) (lf 125357412614188) (lf 1171471) (lf 1171471)) (node (lf 11142328850567662002214) (lf 12013797408) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711868629) (lf 1071953475719970864) (lf 16711868629) (lf 16711868629)) (lf 141304358985967)) (node (node (lf 10330428900450345598984) (lf 131956697751652) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515699) (lf 738665111048454152) (lf 1515699) (lf 1515699)) (lf 8657838161) (lf 3522841)) (node (node (lf 122606352326807) (lf 1080956280014962716) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592287) (lf 1152998479011299340) (lf 4362592287) (lf 4362592287)) (lf 68726792429613) (lf 3178845))) (node (node (node (lf 4630814725) (lf 954870333587488792) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682362613892) (lf 1144046259633373248) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15906480325) (lf 882793493264105504) (lf 15906480325) (lf 15906480325)) (lf 974951)) (node (node (lf 97316511015053) (lf 878307492533633076) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384938639) (lf 12013142086) (lf 131403384938639) (lf 131403384938639)) (node (lf 778331) (lf 999906875724660804) (lf 778331) (lf 778331)) (lf 70927023841345)) (node (node (lf 1515673) (lf 711654512695427100) (lf 1515673) (lf 1515673)) (node (lf 3825639449) (lf 9127460872) (lf 3825639449) (lf 3825639449)) (lf 15504007331) (lf 3359023)) (node (node (lf 8191210140077751713934) (lf 9297942725255005323292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 84671925010446) (lf 17114325167) (lf 17114325167)) (lf 69826438324271) (lf 3424615))) (node (node (node (lf 4764852231) (lf 131951864864796) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663461) (lf 1144052859924365436) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972559) (lf 792723699739787300) (lf 14966972559) (lf 14966972559)) (lf 8523833435)) (node (node (lf 1237139) (lf 1144021520219095098) (lf 1237139) (lf 1237139)) (node (lf 132503030849681) (lf 974928) (lf 132503030849681) (lf 132503030849681)) (node (lf 1567320846489043028) (lf 1062971565098647622) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 141304224751857)) (node (node (lf 981886983952629915) (lf 131954281414720) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622825) (lf 78074720927756) (lf 16711622825) (lf 16711622825)) (lf 1062975421309026468) (lf 3506487)) (node (node (lf 106113677910169) (lf 1135039057962696732) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 9530032142) (lf 141300197744801) (lf 141300197744801)) (lf 9372026984762097385646) (lf 3252619))) (node (node (node (lf 756688309476966532) (lf 878300894658461736) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 792726454291169416) (lf 78073312100366) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295916741) (lf 1071946878650286116) (lf 14295916741) (lf 14295916741)) (lf 141304224768237)) (node (node (lf 954862087519273092) (lf 1135023667417153620) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1387139475112869924) (lf 76974940848136) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 140202833862815) (lf 1153051255569743952) (lf 140202833862815) (lf 140202833862815)) (lf 3227913)) (node (node (lf 1286285) (lf 1144052853481914492) (lf 1286285) (lf 1286285)) (node (lf 16980123835) (lf 9445471633052583362572) (lf 16980123835) (lf 16980123835)) (lf 7315742819) (lf 3342661)) (node (node (lf 8264866511433774596240) (lf 1080966176425066536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1859779) (lf 738675005982015514) (lf 1859779) (lf 1859779)) (lf 2007251) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 107212853870620) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 1144046258022760488) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 792718201510559770) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2056371)) (node (node (lf 221195) (lf 131952669949963) (lf 221195) (lf 221195)) (node (lf 15704998062) (lf 1112496870435356698) (lf 15704998062) (lf 15704998062)) (node (lf 2007253) (lf 130852890460196) (lf 2007253) (lf 2007253)) (lf 17249050861)) (node (node (lf 10268893331) (lf 131955758227542) (lf 10268893331) (lf 10268893331)) (node (lf 1515701) (lf 7231817306008113594376) (lf 1515701) (lf 1515701)) (node (lf 9371954918371161194654) (lf 130857722298476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293453)) (node (node (lf 52229017165839) (lf 1135039057694261272) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980123829) (lf 882782497476739084) (lf 16980123829) (lf 16980123829)) (lf 15906726115) (lf 3342667))) (node (node (node (lf 1597575) (lf 16107724944) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 1144052852273938476) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695949) (lf 1071941381092147226) (lf 1695949) (lf 1695949)) (lf 16712114389)) (node (node (lf 96216999387271) (lf 878300895061114926) (lf 96216999387271) (lf 96216999387271)) (node (lf 16040468655) (lf 98417297195044) (lf 16040468655) (lf 16040468655)) (node (lf 16711950549) (lf 122057602613296) (lf 16711950549) (lf 16711950549)) (lf 141304358756543)) (node (node (lf 1261038684137005064) (lf 1117019164512288870) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1564851) (lf 792708306576998408) (lf 1564851) (lf 1564851)) (lf 17248821471) (lf 3490079)) (node (node (lf 122606218076311) (lf 1008892084880769052) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228243487) (lf 1152998479011381260) (lf 4228243487) (lf 4228243487)) (lf 1639378441399468076) (lf 3277151))) (node (node (node (lf 1155205) (lf 1135014318682636312) (lf 1155205) (lf 1155205)) (node (lf 11342766243) (lf 1144046260975550548) (lf 11342766243) (lf 11342766243)) (node (lf 5436465223) (lf 10738073632) (lf 5436465223) (lf 5436465223)) (lf 2023639)) (node (node (lf 97316510998665) (lf 131954483036212) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622125) (lf 2023494) (lf 35737416622125) (lf 35737416622125)) (node (lf 16846151899) (lf 122058944790596) (lf 16846151899) (lf 16846151899)) (lf 70926889590849)) (node (node (lf 1269787) (lf 131951865495580) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 9445732839631948070920) (lf 3825541145) (lf 3825541145)) (lf 13134604257418382426148) (lf 3326257)) (node (node (lf 53328528793625) (lf 9297996768450533867548) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 90169483231246) (lf 70922862469153) (lf 70922862469153)) (lf 13503584176538181550126) (lf 3260781))) (node (node (node (lf 11208351879) (lf 878304192522305566) (lf 11208351879) (lf 11208351879)) (node (lf 10920724715757726105608) (lf 135798813491208) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 102157552558725185994768402) (lf 107763145932836) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980598971)) (node (node (lf 12147957907) (lf 1035935129564659776) (lf 12147957907) (lf 12147957907)) (node (lf 864788446912512144) (lf 140754065293392) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1826911) (lf 1071986461069115462) (lf 1826911) (lf 1826911)) (lf 141303956250817)) (node (node (lf 2214830107) (lf 131955757809750) (lf 2214830107) (lf 2214830107)) (node (lf 11585104751532957909018) (lf 693631313126834188) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 61029808136231) (lf 3473723)) (node (node (lf 88521223381137) (lf 954849988058644510) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115288670369) (lf 9530114062) (lf 106115288670369) (lf 106115288670369)) (lf 141303419347121) (lf 3473785)))) (node (node (node (node (lf 90119) (lf 107214061830190) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 131954280759340) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 882790194729222170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007157)) (node (node (lf 1206988891270258698) (lf 1144021519011135528) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926672416805) (lf 135800021450778) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104419007622332438) (lf 8191237171017337569328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70927023726687)) (node (node (lf 10671546515) (lf 1026943873429831776) (lf 10671546515) (lf 10671546515)) (node (lf 2007221) (lf 6051252706886319079432) (lf 2007221) (lf 2007221)) (lf 1843297) (lf 3260687)) (node (node (lf 86441664369572614550798358) (lf 8412426952121298173980) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1135012671697354908) (lf 8707745985290935238668) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 16846282987) (lf 3293521))) (node (node (node (lf 873787397950718084) (lf 878287699444989976) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130181) (lf 8412724209487914467392) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695939) (lf 130852219371546) (lf 1695939) (lf 1695939)) (lf 16980549813)) (node (node (lf 783713206245908614) (lf 1026927929101942830) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458762415) (lf 16577331248) (lf 131404458762415) (lf 131404458762415)) (node (lf 136354475983060) (lf 140749300564016) (lf 136354475983060) (lf 136354475983060)) (lf 9445881521099734106302)) (node (node (lf 10805780631) (lf 138554572824700) (lf 10805780631) (lf 10805780631)) (node (lf 1564823) (lf 8191237149027105013768) (lf 1564823) (lf 1564823)) (lf 140752589668512) (lf 3326241)) (node (node (lf 122606218043535) (lf 1134992876326191132) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 130851279847436) (lf 12953575599) (lf 12953575599)) (lf 9298240007368016167116) (lf 3514795))) (node (node (node (lf 1613957) (lf 878300893853155356) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 1144046261780856928) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 122056528871456) (lf 6375989319) (lf 6375989319)) (lf 1693423836756623416)) (node (node (lf 792713258540826760) (lf 878307492936286266) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1369129474381430828) (lf 140754065293382) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1126021967331868826) (lf 140750642741316) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304359002337)) (node (node (lf 85232590957989897477251082) (lf 1008898685172187176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622761) (lf 8781713103371979554824) (lf 12416622761) (lf 12416622761)) (lf 125909316706469) (lf 3473717)) (node (node (lf 53330676293661) (lf 9298113862040845713436) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806492703664705503264) (lf 96766553096206) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 140203907735759) (lf 3285391))) (node (node (node (lf 9740061028098481635332) (lf 1008913529518686238) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 806234502648332300) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698602707) (lf 999889283538534436) (lf 14698602707) (lf 14698602707)) (lf 16846119099)) (node (node (lf 14295670937) (lf 1144021520621748288) (lf 14295670937) (lf 14295670937)) (node (lf 483379) (lf 15973376110) (lf 483379) (lf 483379)) (node (lf 52232909938719) (lf 1062971565098647632) (lf 52232909938719) (lf 52232909938719)) (lf 9482770506747171569856)) (node (node (lf 10805813403) (lf 1144037460319125600) (lf 10805813403) (lf 10805813403)) (node (lf 2056379) (lf 87970325725196) (lf 2056379) (lf 2056379)) (lf 135255904018658) (lf 3375425)) (node (node (lf 123705863938193) (lf 1080980469405351966) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 122055320911886) (lf 1597507) (lf 1597507)) (lf 140753663541424) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 116561319952468) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1144030862041055276) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436399685) (lf 84667764621338) (lf 5436399685) (lf 5436399685)) (lf 8121131061)) (node (node (lf 112159850864772) (lf 107215269134380) (lf 112159850864772) (lf 112159850864772)) (node (lf 61026184060943) (lf 87968916832288) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967038103) (lf 96762392526896) (lf 14967038103) (lf 14967038103)) (lf 115457138711704186634616894)) (node (node (lf 14429642887) (lf 1135030264486920288) (lf 14429642887) (lf 14429642887)) (node (lf 516135) (lf 6493992579054663139336) (lf 516135) (lf 516135)) (lf 70925010329681) (lf 3408153)) (node (node (lf 105014166282395) (lf 756690502258327580) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 9395814412) (lf 1564735) (lf 1564735)) (lf 1941613) (lf 3359063))) (node (node (node (lf 4630585349) (lf 878297595049787416) (lf 4630585349) (lf 4630585349)) (node (lf 1026913085091496068) (lf 9371954901322555981888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1925315) (lf 792721500716531744) (lf 1925315) (lf 1925315)) (lf 9298276040562678857908)) (node (node (lf 927837191354310790) (lf 1135014320159031342) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819226767) (lf 13154803780) (lf 12819226767) (lf 12819226767)) (node (lf 136354475983000) (lf 1062957271447289924) (lf 136354475983000) (lf 136354475983000)) (lf 2105473)) (node (node (lf 1319065) (lf 1144052856904466556) (lf 1319065) (lf 1319065)) (node (lf 9076653869361316282518) (lf 999873890375745544) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15504023779) (lf 3375401)) (node (node (lf 8191210140627843104918) (lf 7895990175650529263644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 6493947546356924235790) (lf 12819325087) (lf 12819325087)) (lf 1135037413930598604) (lf 3457381))) (node (node (node (lf 4764803079) (lf 963877533110681628) (lf 4764803079) (lf 4764803079)) (node (lf 15503515783) (lf 1135039062794535012) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 140748226822176) (lf 6375989263) (lf 6375989263)) (lf 2056315)) (node (node (lf 1204243) (lf 131954483085370) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 135804584968272) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510256157) (lf 130849266335814) (lf 6510256157) (lf 6510256157)) (lf 141304358904033)) (node (node (lf 102815008776339) (lf 138548129792044) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526425) (lf 639588117598289932) (lf 12953526425) (lf 12953526425)) (lf 134705543946405) (lf 3408183)) (node (node (lf 88521357631633) (lf 9298185919634883772444) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575585) (lf 8781532962685419290638) (lf 12953575585) (lf 12953575585)) (lf 9372026984762366017710) (lf 3391859))) (node (node (node (lf 6198790635083801870468) (lf 1135014319085289502) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 98415686582284) (lf 101716705222793) (lf 101716705222793)) (node (lf 1744981) (lf 999889283538616356) (lf 1744981) (lf 1744981)) (lf 8658067565)) (node (node (lf 954862087519273106) (lf 1035944475614822484) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466531) (lf 7231754255613330292744) (lf 1466531) (lf 1466531)) (node (lf 105784551419033653416149022) (lf 15972810832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3514795)) (node (node (lf 10805813389) (lf 139654084034686) (lf 10805813389) (lf 10805813389)) (node (lf 16845856923) (lf 738667310071709708) (lf 16845856923) (lf 16845856923)) (lf 1108016365720846502) (lf 3547567)) (node (node (lf 123708011454617) (lf 1144046257351671838) (lf 123708011454617) (lf 123708011454617)) (node (lf 811075) (lf 140747018862606) (lf 811075) (lf 811075)) (lf 2023669) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 125357412974692) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 136355548954668) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 745551) (lf 1153006175592693786) (lf 745551) (lf 745551)) (lf 7852564533)) (node (node (lf 9961448981879698046982) (lf 16107724844) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567594819598) (lf 16577200160) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150809) (lf 999895880608383024) (lf 14430150809) (lf 14430150809)) (lf 141304358985951)) (node (node (lf 1261025489527685128) (lf 1117018065000661092) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564857) (lf 90169080578056) (lf 1564857) (lf 1564857)) (lf 6510223393) (lf 3162395)) (node (node (lf 105014166282383) (lf 9150341751067296202780) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 999876089399083020) (lf 8523358271) (lf 8523358271)) (lf 1639378441399517284) (lf 3195229))) (node (node (node (lf 9463472261) (lf 1008913529116033048) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8412724220483030745172) (lf 1368103) (lf 1368103)) (node (lf 13758931085) (lf 107762877497376) (lf 13758931085) (lf 13758931085)) (lf 974935)) (node (node (lf 88520417992841) (lf 954870335466537012) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458745999) (lf 7986610246) (lf 131404458745999) (lf 131404458745999)) (node (lf 1007707) (lf 13153992772) (lf 1007707) (lf 1007707)) (lf 70927023808609)) (node (node (lf 101715631349897) (lf 756690508969213980) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 1062924286098538504) (lf 8120639541) (lf 8120639541)) (lf 8634112179769926238370) (lf 3457327)) (node (node (lf 1318945) (lf 9371729701549977747484) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 87970459942926) (lf 17114325151) (lf 17114325151)) (lf 69826438291503) (lf 3457383))) (node (node (node (lf 9597689991) (lf 1116999920441557020) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 98415418064904) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714383) (lf 96768029491236) (lf 16040714383) (lf 16040714383)) (lf 8523833403)) (node (node (lf 1269907) (lf 954870336271843392) (lf 1269907) (lf 1269907)) (node (lf 106114751733905) (lf 2023504) (lf 106114751733905) (lf 106114751733905)) (node (lf 1567305452923551772) (lf 1071978764487606342) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 141304224751841)) (node (node (lf 981886983818403986) (lf 1116998270368809024) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622809) (lf 8781289767206029213708) (lf 16711622809) (lf 16711622809)) (lf 1099004218327990436) (lf 3522871)) (node (node (lf 123705863954585) (lf 1144046257217454108) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953526433) (lf 1062927584633339918) (lf 12953526433) (lf 12953526433)) (lf 9372022478413690945710) (lf 3375481))) (node (node (node (lf 756688309946753158) (lf 878307491728326696) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 828759099802173576) (lf 135799216062478) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1745107) (lf 1153011673150914596) (lf 1745107) (lf 1745107)) (lf 17249050875)) (node (node (lf 1237015) (lf 1144030866671910996) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741530148) (lf 7231763262812585050120) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140202699612319) (lf 1153052355081388112) (lf 140202699612319) (lf 140202699612319)) (lf 3178765)) (node (node (lf 1302559) (lf 702645107706527768) (lf 1302559) (lf 1302559)) (node (lf 12550840477) (lf 7231916387398939181068) (lf 12550840477) (lf 12550840477)) (lf 8255283307) (lf 3162439)) (node (node (lf 8265006124671624773784) (lf 1080969474959999016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1613893) (lf 738675006653104154) (lf 1613893) (lf 1613893)) (lf 2007219) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 107212988088350) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 131953072652332) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 792718202181648410) (lf 954875284410613892) (lf 954875284410613892)) (lf 1859795)) (node (node (lf 1155085) (lf 131954482937896) (lf 1155085) (lf 1155085)) (node (lf 15704998050) (lf 84667093377050) (lf 15704998050) (lf 15704998050)) (node (lf 16443416773) (lf 140748495257636) (lf 16443416773) (lf 16443416773)) (lf 16980549869)) (node (node (lf 10671562903) (lf 1117010368419266646) (lf 10671562903) (lf 10671562903)) (node (lf 12416622757) (lf 693629114103578632) (lf 12416622757) (lf 12416622757)) (node (lf 9371954918371161129118) (lf 140753327095916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326221)) (node (node (lf 52228882915343) (lf 1144046256949018648) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980123805) (lf 882782498147827724) (lf 16980123805) (lf 16980123805)) (lf 16846266603) (lf 3178833))) (node (node (node (lf 1335443) (lf 136352529252472) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 1135039059573309492) (lf 125905424130211) (lf 125905424130211)) (node (lf 1679555) (lf 1153006175592775706) (lf 1679555) (lf 1679555)) (lf 16712114357)) (node (node (lf 96217938927759) (lf 878307492130979886) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 1112496871911751728) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101239449) (lf 8781650074967428808752) (lf 15101239449) (lf 15101239449)) (lf 140204578824415)) (node (node (lf 10805780631) (lf 1135033563021803622) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 96766150443016) (lf 1466535) (lf 1466535)) (lf 15101321377) (lf 3178785)) (node (node (lf 105014032031887) (lf 1026906483658686492) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 122055186694156) (lf 8523341871) (lf 8523341871)) (lf 139104396091621) (lf 3318163))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 11074117765) (lf 11074117765)) (node (lf 11745435815) (lf 9298185957018279116896) (lf 11745435815) (lf 11745435815)) (node (lf 6376005711) (lf 1062937480238071840) (lf 6376005711) (lf 6376005711)) (lf 1693423836756623476)) (node (node (lf 97317584773261) (lf 1116999922052169780) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622121) (lf 129754385449030) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070875) (lf 8781650085962545086532) (lf 14967070875) (lf 14967070875)) (lf 70926889394241)) (node (node (lf 32437673631771) (lf 1116978479159509020) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 129751499767816) (lf 8120639529) (lf 8120639529)) (lf 13134604253569890156580) (lf 3375413)) (node (node (lf 53330676293663) (lf 9371783744745506291740) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238511067168) (lf 792711604440793102) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 140203907735787) (lf 3309933))) (node (node (node (lf 747680011046158471) (lf 878307491057238046) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 10920724719606218145800) (lf 12013600776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14430150867) (lf 8707745998485074772004) (lf 14430150867) (lf 14430150867)) (lf 17114816747)) (node (node (lf 12147990681) (lf 131954483134528) (lf 12147990681) (lf 12147990681)) (node (lf 1080969475564880016) (lf 16577708126) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 69825498701911) (lf 1153051255569743942) (lf 69825498701911) (lf 69825498701911)) (lf 141303419248833)) (node (node (lf 1946378253) (lf 1026943870007279712) (lf 1946378253) (lf 1946378253)) (node (lf 1564859) (lf 693631313797922828) (lf 1564859) (lf 1564859)) (lf 13208400242012121219110) (lf 3506491)) (node (node (lf 106113677893785) (lf 1026907583170314270) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695649) (lf 1062927584633421838) (lf 141300197695649) (lf 141300197695649)) (lf 140753663541484) (lf 3506553)))) (node (node (node (node (lf 155655) (lf 107214464483380) (lf 155655) (lf 155655)) (node (lf 1859747) (lf 963886874261880876) (lf 1859747) (lf 1859747)) (node (lf 6912925767) (lf 8191237158922709663770) (lf 6912925767) (lf 6912925767)) (lf 8389599349)) (node (node (lf 9887652997285959254020) (lf 107214061027372) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 12013748250) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248573974) (lf 107763951239216) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 70927023726655)) (node (node (lf 14429642899) (lf 1035951072684589152) (lf 14429642899) (lf 14429642899)) (node (lf 516153) (lf 6493974564656153624584) (lf 516153) (lf 516153)) (lf 6510338129) (lf 3293455)) (node (node (lf 86441664369572614550765582) (lf 1080950782456741916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138551351525532) (lf 8781532961585907662860) (lf 138551351525532) (lf 138551351525532)) (lf 1958123) (lf 3342673))) (node (node (node (lf 1089541) (lf 878288798956634136) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 1080987068756918336) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794255) (lf 738678305187987488) (lf 1794255) (lf 1794255)) (lf 16443547861)) (node (node (lf 927828394321764486) (lf 1035935128356700206) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 131403519221903) (lf 135802839941188) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159665344664) (lf 107757508804676) (lf 123159665344664) (lf 123159665344664)) (lf 9445881521099733975230)) (node (node (lf 10268893321) (lf 139654084452478) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 107761266884616) (lf 2023615) (lf 2023615)) (lf 1859683) (lf 3195173)) (node (node (lf 122608365592719) (lf 1144000075715149852) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 140746884644876) (lf 12953575583) (lf 12953575583)) (lf 1135039063399416036) (lf 3539297))) (node (node (node (lf 13221798021) (lf 878304192388087836) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 9298276029010826690656) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 9445732852826087604256) (lf 7449731143) (lf 7449731143)) (lf 17249018101)) (node (node (lf 792721505079378060) (lf 954870335869190202) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1369129474381414440) (lf 122052099571763) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8389402715) (lf 122052099571782) (lf 8389402715) (lf 8389402715)) (lf 141304358969585)) (node (node (lf 85232590957988797898440714) (lf 131952670801960) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 6051171644292049518604) (lf 12416622745) (lf 12416622745)) (lf 134706081079493) (lf 3506485)) (node (node (lf 53330676293657) (lf 1080981568782778396) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268019740704) (lf 8781442890692871716878) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 140203907735727) (lf 3309935))) (node (node (node (lf 92918464454791) (lf 1026927928028200990) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716705222821) (lf 1112496869495832588) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430134419) (lf 11006427172) (lf 14430134419) (lf 14430134419)) (lf 9372081034554964132026)) (node (node (lf 14295670941) (lf 963886881576763476) (lf 14295670941) (lf 14295670941)) (node (lf 417811) (lf 16577839214) (lf 417811) (lf 417811)) (node (lf 69825364451359) (lf 1071978764487606352) (lf 69825364451359) (lf 69825364451359)) (lf 9482770506746634698944)) (node (node (lf 10537361549) (lf 131956831551590) (lf 10537361549) (lf 10537361549)) (node (lf 16845856923) (lf 9445453618654073847820) (lf 16845856923) (lf 16845856923)) (lf 1108016365720846502) (lf 3408193)) (node (node (lf 123708011454621) (lf 8412724190796216795166) (lf 123708011454621) (lf 123708011454621)) (node (lf 565315) (lf 8781650056275731136526) (lf 565315) (lf 565315)) (lf 140753663525040) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 117660831580246) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 131956428505132) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294601) (lf 10335338522) (lf 4765294601) (lf 4765294601)) (lf 8389566565)) (node (node (lf 112160656195725) (lf 116561319460908) (lf 112160656195725) (lf 112160656195725)) (node (lf 61026049777679) (lf 135800424103968) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951382) (lf 11811733552) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 115457138711701987074490430)) (node (node (lf 7895918115861830975622) (lf 1144037463741677664) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 319511) (lf 7231862342004387381256) (lf 319511) (lf 319511)) (lf 53332689952801) (lf 3424537)) (node (node (lf 122606352326811) (lf 6420223628153316507676) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 1062926485121712140) (lf 4362592315) (lf 4362592315)) (lf 68726792478821) (lf 3424599))) (node (node (node (lf 2483134469) (lf 878300893584719896) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 1117024661869101120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925339) (lf 96767761055776) (lf 1925339) (lf 1925339)) (lf 991351)) (node (node (lf 79724190736521) (lf 1144021519413788718) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040583343) (lf 16577495108) (lf 16040583343) (lf 16040583343)) (node (lf 136354475966616) (lf 1071964470836248644) (lf 136354475966616) (lf 136354475966616)) (lf 70927023841401)) (node (node (lf 12416393353) (lf 1008889889079164952) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 9127378952) (lf 1515577) (lf 1515577)) (lf 15772459235) (lf 3424553)) (node (node (lf 8191210140627843104910) (lf 8486285986010308657180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 693632412638461966) (lf 17114325179) (lf 17114325179)) (lf 1135039063399366860) (lf 3359079))) (node (node (node (lf 1543626759) (lf 1008913529384468508) (lf 1543626759) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 1135043461646352504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 7231916400593078714404) (lf 7449731087) (lf 7449731087)) (lf 8523849851)) (node (node (lf 1812127763) (lf 1116999922454822970) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783057) (lf 655411) (lf 106114751783057) (lf 106114751783057)) (node (lf 8389402653) (lf 140746078945350) (lf 8389402653) (lf 8389402653)) (lf 141304358904001)) (node (node (lf 837756402579759250) (lf 131953073455150) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 639588118269378572) (lf 16711688377) (lf 16711688377)) (lf 1099008066820260036) (lf 3424567)) (node (node (lf 123705863954589) (lf 9371972895929856196636) (lf 123705863954589) (lf 123705863954589)) (node (lf 17248559295) (lf 78070694854670) (lf 17248559295) (lf 17248559295)) (lf 8855513644349823500462) (lf 3424627))) (node (node (node (lf 684626317392527492) (lf 1144021518340046878) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6789194545579406164104) (lf 12013633548) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7852433477) (lf 11006509092) (lf 7852433477) (lf 7852433477)) (lf 8389566573)) (node (node (lf 954862087250788484) (lf 131955624009812) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466515) (lf 630578719320277000) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424664121374) (lf 17180917840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 1319069) (lf 1135043455203901560) (lf 1319069) (lf 1319069)) (node (lf 12953542837) (lf 8191093036038052151308) (lf 12953542837) (lf 12953542837)) (lf 1925227) (lf 3195205)) (node (node (lf 123708011454609) (lf 954855485616783400) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 87971265249306) (lf 1614019) (lf 1614019)) (lf 2056437) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 126456924602470) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 138554572242988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876623) (lf 999883785980477466) (lf 876623) (lf 876623)) (lf 7852433461)) (node (node (lf 9961593097067773902854) (lf 136352529055788) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879702695) (lf 792723702357032996) (lf 11879702695) (lf 11879702695)) (node (lf 16711950551) (lf 11811815472) (lf 16711950551) (lf 16711950551)) (lf 141304358985919)) (node (node (lf 1261038684137005078) (lf 1135032463510175844) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515687) (lf 9445471630853560107016) (lf 1515687) (lf 1515687)) (lf 8657838113) (lf 3195163)) (node (node (lf 122606352326799) (lf 9297915703657241051164) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341807) (lf 9395896332) (lf 4228341807) (lf 4228341807)) (lf 1639370194860933164) (lf 3277149))) (node (node (node (lf 1122437) (lf 1026927927625547800) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 9298185950421209350228) (lf 3154452519) (lf 3154452519)) (node (lf 15906480269) (lf 87966299504672) (lf 15906480269) (lf 15906480269)) (lf 2040055)) (node (node (lf 97316511015049) (lf 1008913530995081268) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715618958) (lf 573491) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 745499) (lf 1062957271447371844) (lf 745499) (lf 745499)) (lf 70927023808577)) (node (node (lf 10805780617) (lf 85771571003420) (lf 10805780617) (lf 10805780617)) (node (lf 4362543145) (lf 1071931485487497224) (lf 4362543145) (lf 4362543145)) (lf 1876069) (lf 3178801)) (node (node (lf 18144022470681) (lf 1080962877084827676) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 7231862345302922264590) (lf 1581121) (lf 1581121)) (lf 13503584176538450182222) (lf 3506535))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061861) (lf 74772159815688) (lf 31339370061861) (lf 31339370061861)) (node (lf 130856783569038) (lf 882795691616272420) (lf 130856783569038) (lf 130856783569038)) (lf 17114833147)) (node (node (lf 1728659) (lf 963877535526600768) (lf 1728659) (lf 1728659)) (node (lf 132504104607913) (lf 135805524607056) (lf 132504104607913) (lf 132504104607913)) (node (lf 1567320846489042972) (lf 15838576710) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 141304224686305)) (node (node (lf 981886983952621714) (lf 1135012668878323776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9150449853405299277976) (lf 6051225687487578062860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9003074083391570215076) (lf 3359035)) (node (node (lf 106113677910161) (lf 9298275991627431346204) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953460897) (lf 1071934784022298638) (lf 12953460897) (lf 12953460897)) (lf 141303419363565) (lf 3408249))) (node (node (node (lf 756688309946753156) (lf 954870334661230632) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 828759099802157192) (lf 98415820800014) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14295916741) (lf 122056797306916) (lf 14295916741) (lf 14295916741)) (lf 16980599021)) (node (node (lf 2080579607) (lf 1008923977362178134) (lf 2080579607) (lf 2080579607)) (node (lf 1387172460663054386) (lf 78074452492296) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 140202699579551) (lf 129757271130206) (lf 140202699579551) (lf 140202699579551)) (lf 3195149)) (node (node (lf 18144022454287) (lf 1080949682676662296) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980074677) (lf 792710504929165324) (lf 16980074677) (lf 16980074677)) (lf 7449960547) (lf 3162443)) (node (node (lf 8265006124671624773776) (lf 1080987067146305576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6778691653) (lf 8191093043734633545754) (lf 6778691653) (lf 6778691653)) (lf 2023651) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 107213659177000) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 954865381221548076) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 96767358402586) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1859763)) (node (node (lf 1206980094170578948) (lf 1116999921246863400) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128655344124066) (lf 135800021368858) (lf 128655344124066) (lf 128655344124066)) (node (lf 1761367) (lf 882802288686039088) (lf 1761367) (lf 1761367)) (lf 1153060609606975724)) (node (node (lf 10268893319) (lf 1135024766928781398) (lf 10268893319) (lf 10268893319)) (node (lf 1482917) (lf 693629114774667272) (lf 1482917) (lf 1482917)) (node (lf 9371954918370892693662) (lf 140753461313646) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162383)) (node (node (lf 52228882882575) (lf 6420178592157042720796) (lf 52228882882575) (lf 52228882882575)) (node (lf 105565599989916) (lf 8191237151226128269324) (lf 105565599989916) (lf 105565599989916)) (lf 1941739) (lf 3211601))) (node (node (node (lf 1597587) (lf 138551552508028) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 1080980471284400186) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794253) (lf 122056126218266) (lf 1794253) (lf 1794253)) (lf 16980549861)) (node (node (lf 113811198713999) (lf 954870335063883822) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221927) (lf 98418102501424) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711852185) (lf 129754184122416) (lf 16711852185) (lf 16711852185)) (lf 140203773386943)) (node (node (lf 10268893321) (lf 1144040762276560998) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 882780298453483528) (lf 1466519) (lf 1466519)) (lf 141302345490593) (lf 3211553)) (node (node (lf 122606218076303) (lf 131951864676380) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 8781650055176219508748) (lf 8523341855) (lf 8523341855)) (lf 132507057823949) (lf 3342687))) (node (node (node (lf 13221601413) (lf 878288799225069596) (lf 13221601413) (lf 13221601413)) (node (lf 11342766215) (lf 1117024664016584800) (lf 11342766215) (lf 11342766215)) (node (lf 7449747535) (lf 1071944679627030560) (lf 7449747535) (lf 7449747535)) (lf 13872528070710259515448)) (node (node (lf 97317584773257) (lf 1135014320561684532) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416605737) (lf 135805524607046) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569883) (lf 129755526299716) (lf 14698569883) (lf 14698569883)) (lf 70926620958785)) (node (node (lf 85231410240267290920763402) (lf 1134992877669023772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639513) (lf 130851011411976) (lf 8120639513) (lf 8120639513)) (lf 130307497681093) (lf 3391797)) (node (node (lf 35736342732825) (lf 1080969474154692636) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806492703664705568816) (lf 792711605111881742) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 140203907735783) (lf 3342701))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 16577003528) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698586323) (lf 8781532974780047196196) (lf 14698586323) (lf 14698586323)) (lf 17114816731)) (node (node (lf 14295474329) (lf 1116999922857476160) (lf 14295474329) (lf 14295474329)) (node (lf 1080969475564830864) (lf 15839158380) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 53332690001951) (lf 1153052355081388102) (lf 53332690001951) (lf 53332690001951)) (lf 9482770506747171700960)) (node (node (lf 2214830093) (lf 131956428898400) (lf 2214830093) (lf 2214830093)) (node (lf 12819325083) (lf 84671790792716) (lf 12819325083) (lf 12819325083)) (lf 13208400238163494748198) (lf 3522875)) (node (node (lf 123705863938201) (lf 1134993975837818910) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197630113) (lf 1071934784022380558) (lf 141300197630113) (lf 141300197630113)) (lf 132507124990128) (lf 3539321)))) (node (node (node (node (lf 286727) (lf 107214867136570) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 1117009263874179116) (lf 1351717) (lf 1351717)) (node (lf 6912794631) (lf 107762474844186) (lf 6912794631) (lf 6912794631)) (lf 8121131109)) (node (node (lf 85771571798148) (lf 107214463729708) (lf 85771571798148) (lf 85771571798148)) (node (lf 59926403915789) (lf 87966299349024) (lf 59926403915789) (lf 59926403915789)) (node (lf 14967038163) (lf 8707746005082144538672) (lf 14967038163) (lf 14967038163)) (lf 115457138711704186634747998)) (node (node (lf 10671546503) (lf 131956429316192) (lf 10671546503) (lf 10671546503)) (node (lf 466983) (lf 720650712538939400) (lf 466983) (lf 466983)) (lf 8657838175) (lf 3326223)) (node (node (lf 88521357615255) (lf 9150296715071022415900) (lf 88521357615255) (lf 88521357615255)) (node (lf 138550948823196) (lf 76971183226892) (lf 138550948823196) (lf 138550948823196)) (lf 1925347) (lf 3342675))) (node (node (node (lf 872488965) (lf 878294296514854936) (lf 872488965) (lf 872488965)) (node (lf 810740302977712260) (lf 9150593972437638709312) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1925327) (lf 90170691190816) (lf 1925327) (lf 1925327)) (lf 16443547829)) (node (node (lf 927837190414786694) (lf 131954482987054) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745419407) (lf 107764152664132) (lf 11745419407) (lf 11745419407)) (node (lf 1117015867253227672) (lf 999906875724578884) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9445881518900173848766)) (node (node (lf 10805780617) (lf 1135043458626453624) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 8781532959386884407304) (lf 1368215) (lf 1368215)) (lf 6913040483) (lf 3227941)) (node (node (lf 7010483411371519295630) (lf 6862972507520915324956) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 8781713105571002810380) (lf 17114341567) (lf 17114341567)) (lf 1080994218402152652) (lf 3391845))) (node (node (node (lf 1105927) (lf 878307490923020316) (lf 1105927) (lf 1105927)) (node (lf 11745419399) (lf 9372063005305799114848) (lf 11745419399) (lf 11745419399)) (node (lf 5302181903) (lf 129753110380576) (lf 5302181903) (lf 5302181903)) (lf 17249018041)) (node (node (lf 792721505079378056) (lf 1008913531397734458) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106114751783081) (lf 122057803939920) (lf 106114751783081) (lf 106114751783081)) (node (lf 8389353557) (lf 655430) (lf 8389353557) (lf 8389353557)) (lf 141304358969569)) (node (node (lf 85232590957989897410068490) (lf 125353990062124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 6493893502061884063756) (lf 16711622837) (lf 16711622837)) (lf 134706081079461) (lf 3522869)) (node (node (lf 10625756950164884652056) (lf 8412724189696705167388) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806492703664302850080) (lf 882783597659455502) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 140203773452463) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 131954482855966) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121808009) (lf 76970511982604) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698569875) (lf 1062939679261245476) (lf 14698569875) (lf 14698569875)) (lf 2072701)) (node (node (lf 810733705035399300) (lf 1008922877850550356) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1482931) (lf 17181892736) (lf 1482931) (lf 1482931)) (node (lf 69825364418591) (lf 1153043558988234832) (lf 69825364418591) (lf 69825364418591)) (lf 9482770504547611443392)) (node (node (lf 1286299) (lf 136355549151352) (lf 1286299) (lf 1286299)) (node (lf 12819325083) (lf 7231862344203410636812) (lf 12819325083) (lf 12819325083)) (lf 135255434215590) (lf 3440961)) (node (node (lf 106113677861009) (lf 1080989265498505246) (lf 106113677861009) (lf 106113677861009)) (node (lf 581699) (lf 129751902421006) (lf 581699) (lf 581699)) (lf 1007715) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 123154966773827) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 131956696973356) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399625) (lf 1062934181703106586) (lf 5436399625) (lf 5436399625)) (lf 8389566549)) (node (node (lf 112160656171140) (lf 123158389325868) (lf 112160656171140) (lf 112160656171140)) (node (lf 11142112670088899641358) (lf 1112511164489383968) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15101255893) (lf 1062946276331012144) (lf 15101255893) (lf 15101255893)) (lf 115457101795695841518534718)) (node (node (lf 1253401) (lf 1035953271707844708) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 738665110377365512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010329633) (lf 3490073)) (node (node (lf 88521357582479) (lf 6862945485923151052828) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592303) (lf 1071933684510670860) (lf 4362592303) (lf 4362592303)) (lf 68726792478765) (lf 3490135))) (node (node (node (lf 4630618117) (lf 878307490654584856) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682161262724) (lf 1135039060378615872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053962173398220994) (lf 8707655924293503942688) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1040503)) (node (node (lf 88520417992845) (lf 878304193998700596) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040452239) (lf 5369282611) (lf 16040452239) (lf 16040452239)) (node (lf 1794139) (lf 1153029265336877124) (lf 1794139) (lf 1794139)) (lf 70927023841377)) (node (node (lf 1253513) (lf 131951597060120) (lf 1253513) (lf 1253513)) (node (lf 4362543157) (lf 999873890375827464) (lf 4362543157) (lf 4362543157)) (lf 15369789603) (lf 3457321)) (node (node (lf 8191210140627843072142) (lf 9150368772665060474908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 693632413309550606) (lf 12819226783) (lf 12819226783)) (lf 1957999) (lf 3408231))) (node (node (node (lf 2617368583) (lf 1026927927893983260) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 1144050660901109880) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 792723699068698660) (lf 16040845519) (lf 16040845519)) (lf 8389615675)) (node (node (lf 5570256915) (lf 1135014320964337722) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607919) (lf 1466448) (lf 132504104607919) (lf 132504104607919)) (node (lf 8389304349) (lf 14898937926) (lf 8389304349) (lf 8389304349)) (lf 141304358772929)) (node (node (lf 981871590655615122) (lf 131953878761530) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416524441) (lf 8190993956846249820172) (lf 12416524441) (lf 12416524441)) (lf 1099008066820260004) (lf 3473719)) (node (node (lf 88521357598865) (lf 1117024659453181980) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691323553) (lf 999877188910628878) (lf 106115691323553) (lf 106115691323553)) (lf 9372026984762365821102) (lf 3539315))) (node (node (node (lf 756683911430455428) (lf 107213658357800) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828759099802173604) (lf 16577036300) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1531287650685304900) (lf 1062939679261327396) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 14020102025499227619436)) (node (node (lf 954862087519223940) (lf 1117009268907638868) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1482805) (lf 630578719991365640) (lf 1482805) (lf 1482805)) (node (lf 140202833862871) (lf 1071986461069115472) (lf 140202833862871) (lf 140202833862871)) (lf 3383707)) (node (node (lf 10805813389) (lf 1144050654458658936) (lf 10805813389) (lf 10805813389)) (node (lf 12953542813) (lf 90169349013516) (lf 12953542813) (lf 12953542813)) (lf 7449976939) (lf 3227973)) (node (node (lf 7084274890716363292816) (lf 1134999473395957800) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1728707) (lf 7231862351899992031258) (lf 1728707) (lf 1728707)) (lf 2007267) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 16107307019) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 139654083887148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876635) (lf 10335420442) (lf 876635) (lf 876635)) (lf 16980582645)) (node (node (lf 9961593105863866925062) (lf 138551552344108) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12819243183) (lf 98417297113124) (lf 12819243183) (lf 12819243183)) (node (lf 15101255833) (lf 1062946276331094064) (lf 15101255833) (lf 15101255833)) (lf 141304358887647)) (node (node (lf 1261038683667218440) (lf 1144039662764933220) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515671) (lf 7231916385199915925512) (lf 1515671) (lf 1515671)) (lf 70925010214945) (lf 3277083)) (node (node (lf 122608365609119) (lf 9371702679952213475356) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341791) (lf 1062926485121794060) (lf 4228341791) (lf 4228341791)) (lf 1639378441399517228) (lf 3342685))) (node (node (node (lf 11074084997) (lf 131954482806808) (lf 11074084997) (lf 11074084997)) (node (lf 6912548903) (lf 1117024663211278420) (lf 6912548903) (lf 6912548903)) (node (lf 129756131000460) (lf 10737991712) (lf 129756131000460) (lf 129756131000460)) (lf 2089207)) (node (node (lf 97317584773263) (lf 1026927929504596020) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450033) (lf 1466438) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 1071964470836330564) (lf 6376087579) (lf 6376087579)) (lf 70927023611969)) (node (node (lf 12416458905) (lf 837755302262030364) (lf 12416458905) (lf 12416458905)) (node (lf 4362543129) (lf 122054918258696) (lf 4362543129) (lf 4362543129)) (lf 59930162520101) (lf 3211569)) (node (node (lf 35736342749213) (lf 1080966175619760156) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356162593) (lf 738668408912248846) (lf 35738356162593) (lf 35738356162593)) (lf 13503516619794991923246) (lf 3178861))) (node (node (node (lf 11208302727) (lf 1144021518205829148) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 98415418146824) (lf 26940786647049) (lf 26940786647049)) (node (lf 184724396580942) (lf 882795692287361060) (lf 184724396580942) (lf 184724396580942)) (lf 16980599019)) (node (node (lf 10403111059) (lf 1008913531800387648) (lf 10403111059) (lf 10403111059)) (node (lf 132503030800529) (lf 130853897093200) (lf 132503030800529) (lf 132503030800529)) (node (lf 1567320846086340636) (lf 15972810822) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 141304224686273)) (node (node (lf 1286173) (lf 1144019868133081152) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 6493947545257412608012) (lf 1531963) (lf 1531963)) (lf 1099008066820014244) (lf 3391803)) (node (node (lf 123705863954577) (lf 9372080982320913285148) (lf 123705863954577) (lf 123705863954577)) (node (lf 17248559281) (lf 1152999578522927118) (lf 17248559281) (lf 17248559281)) (lf 132507192107185) (lf 3424633))) (node (node (node (lf 106507) (lf 1008913530189774888) (lf 106507) (lf 106507)) (node (lf 12483674274) (lf 12013649934) (lf 12483674274) (lf 12483674274)) (node (lf 16443416773) (lf 8781650068370359042084) (lf 16443416773) (lf 16443416773)) (lf 141304224719085)) (node (node (lf 5838675991) (lf 1026938375871692886) (lf 5838675991) (lf 5838675991)) (node (lf 11363716797751741530148) (lf 5903651732698609958920) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9371954918371161194702) (lf 130856782774366) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244301)) (node (node (lf 34636831121435) (lf 8412426949922274918424) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980074653) (lf 792710505600253964) (lf 16980074653) (lf 16980074653)) (lf 8255299691) (lf 3195211)) (node (node (lf 8265006124671624741008) (lf 1117024660258488360) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953940565910645915652) (lf 90170288537626) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2056419) (lf 123158389325835))))))
set_option maxRecDepth 524288 in
private def p25371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac631f86b08d5718fc355447187ee11c2202c3f508091abe31f86ae8adf19042b745738c8215ca2b5c6410ad5343630d8d0c8adb19042b645718c8215c229dc3f90a75100e1fa840288170fd4205440987ea1022203c3f5080d125632184948f9b116c72d47cb87ea34423d1c7cb0f450c161998131060a03ba3d2c7a50f99399e34585c09ccb116c15685d49bc3116c6f04e6387c6398602e805f0665397e2bb85c080fb00ec048407b80f6005c03e4e5d8b1a08e61518280846308e400d82309cb7018c15c80ae834306841994e2f9c5e112c2268cec8eb70c5c3b9875a8e3b1fac38e4e59804a03d2715c58f1c5535ee1998063055e02ca3cdcd7b0f351bf63f586fc9caf0fd402684069cab199c3564e5385660cca350c6a10576175a728c2b71a25393e28e84dc9c9b0adc2c682809c970bdc07a4e49827a07fa723c13303f1391610382848f731f843dc4e438b1a0a0a3a1c7690e85390623286089bbb0adc2c68ddc8fa71f4c2f84e3f804208ca71ec021045d38ce15b858d1c651c8e3d587229c7338e43044e3b9c2a1e1a6fac1a71be91f063e087eb0f0d1e563f087949c730fe42c784369c6f16442c786089c6b008413f4e0d80b602d4057472b8d3e38322c5c7690e5516262c585890c1138ce1438021016538c61fa8041080d38be6b78cd308a233326b7c447088a336a3c8cd6f0f2138b601384369c5708341434ddb8a4e376a714c6a70a09389e34f85d69c4b011404b4e2387f21822710c50f09b9387e17b82209c3b00640ad4e1b808a3866103822e8e0b1da43824e17804202ba394c7cb0e5138563f5879a9c2716342eb4e11802e02b2707c58d086d383629185049c1702c4704c0b31c0f016c0684e05856e380e2c68d4c9c03016c05a80ac9bff04043a74dfd80b602ec0564dfb805e37c26fcc35f1bef16341434df581b613140ab4df3805e02226f8c41d1ba137be321863f0a1137b621384231bd7190c31f84fe9bd3082c1404de7835a0ee40594de584e201e26f1c0bf1bc30ab4057471f8f961c7a6efc5e10bad377610382869bb71a7c2824dd9808201e26ebc67b0d0218226eac36b0cd9374e10382329ba337140444dcf8266373624080f09b9704cc24080db009603c26e4c4251b8f0bd4179802a9b8b1cbc2cf437186e219b26e1c6f10b9a1baa6e0c2b7015d1d063d287409b7f10f404b4197832e066c19947c58f4a1f126dec43b012d141e02684088a07141c21685028b9710bc21a85008b8b172c2e284369acf18fc1da8d668d5b18fc3564dbb808210226c4c31f063606e23c1c78308411f6638287690f191be63ec86f88feb36243fa4db98fd61f026dbc4b3095a1b346dac6230ca136ce1d786d507d10d8e175814506c536c60b18daf85d60d8a6d6c7f70fe9194631e83590ca136ae25f81850291369e6d380888eeb1fac3ba4da98e361bea6d3c7050ed21de2684c6391a11369609b80748e931f843a4475d8fee1d726d1c2df01992bfe0b28afe9b43327464a8d9f882632326cec2490add366e0808461091536660da82fc9ae335c417e4d978c7a19426cac13d00e9358e31e8d629b2704f40fd42fb8c6a0cec17d4d91826603ba6c7c63d06b2358a3c9c3b90ba91d3e31a8611091219246c487928deb1bd43a742fd85d20bf26c6c63f0cba1aa26c5c7ef0f2136166c2811e9ad319046b44d898fee1f6a6c1c3450c6a360a39bc7cf0e6d361e3b787df8fc21f7a6c2c6f30fc9360e13286491b031cdc3e787e29aff0d1431a82e90c26084417dc64905f606d63a387dc836306c419581b49afb073c37e8d7b8fd61c9a3b8c6f50ee135e61e28d659aca048238ac7e10e2935de584816515f11eee3e787ba9aeb18f43108d69063a19426b9c63d0c4a0d3c3284d719ad604726b7c7ef0e251f46388811c8def1bdc3e885f09adb35543884d6b8e8e1c4a6b4c5330add1d1e3f787469acf19a435647518dee1d4418b47358fc21cd23dac7f70f69359638a87e10edd358e30f86509ac31dac1e24d5f827a01e238bc11506651bce37987169abb0bc431f86690c11354631c852f1aa1356e09b80789ab30e746abc65706c135563fb87929aa719743554d51881a159a6a7c5871a9b081c1404d238bfe155a2fbc3171a461daa2afc641049a14e42b645598ab217dc2af4d2188420234690877c9a9728d452a86b914ad35260ca8d4781b6055a6a2c62d0aa9350e36b83af0d5935060b98043012134fe21e8d3d808a024a3bbc7d90eed123631d848c9a23011c6884d3b808e10ec049473b8f9e1cea13ec2490ae109e613c831d04f934e601a828901121cfe16486fd0fd61cfa69bc2a30ba934d6380879d8f961e72699c581086d34c609780ee8e631e943984d2f898218221b3c36703260552696c293013d34ae2628436843b00d410e808980fe022204fc081013d34a61ab82769a4f0d4c1f4477b8fd21dea692c3170e8a348e3fb87509a431fa437d4d1f80b2027a68bc3bb0cba345a68ec6fb0e0f1fa43834d1b82520cca38dc7e90e35346638e87eb0e111cbe3e287a50e05087610e86ff0fb21cba1b0c2eb06c1122623084889a2f18fc27c86cb0d59345632082490665344e22d80b284570894115802a9a2310ec20345cf8c7e173c2b9c2510ae5343e24a81090969343619b8d0b85d2085c17d4d098a5e1592322c6350c89) (q (ReplayFast.packedGroup 6 0x3e3617f8d6b023d3e2e6b9822e8b6b183c32245ad8b5a10a42da45738b9215ca3d6c0691b051c6612282768cc31c643d6465f8056371c125833283af197c3308436836f075c05281b6874b0e943484f89802e008411b46cb8cba1b2c3434f878c2619227c2c65b1b5d3e0e32a86909a871b241dc85cd1a853e062e386ae9eff0e641e44f7d81fa04727bdc6c30682191c6c383c89ef316042d84f778cba1ab2710c4b91c413dd601a828f011138460498459033a3842238c4711dc13dce39b874a9ee302fc0ce81fe9edf10d42d74f6d898a351e0b68d469ed700bc7b4c167010d3aae22b8eaa9ecf1e7426c4f6582d235227b1c459033a02b27b0c70f0f193d7e3ac87849ebb05f404e4f5b8d3e140a7acc02f1eaf16747aac72f01113d4e25e84209d6f067475b4f519dd618224f4c1c713d11cf6383873c9bcb04d46f24f4f88a6060c0504f4d8e0e3cf27a5c01f00f13d2626281b69e8f16042eb4ed98b1a3b627a1c0b91e853d1600f80f49e870a8404980af085200841404f2989863ca27a0c4c309823cba3bec7c50ef93cfe01c854107fd3cf602c844f01393c661ff84731e31380670083b71c193cee14980a09e7300ec7914d2d88aa34b2270c6730a3a138279bc33b0c8d3cd633483b50d553cce22c81a71c013cc63d786769e5f151c2a686089e5b346c7838f2b8e1e1e7a794c591086d3c9e0be8dda9e4b011c21d8f238186024a78dc5411df9086617b82189db701041fa84391c6210142a38edb1e363ad2790c141025a0cca78fc4510eb13c761fe88e09ca70abc7294d1b8a22346a78dc4c9086d3c66069801301ee0bdc10f4767844e00aa2f8c7670be13c5e0c084bf029106960308063066506860d281a09e2b3b8421b4f1388723ab2788c04b08723a6a787c4bd02fa1c7c0a44f0d826a3982785c7510e6609926cdc1371b35356e01e8d5a9e1300fc03a807904de0332783c45303060272782c03d026e03c2781c48f08e13c0602c844f02fa058477fc09d1a3a021a77ec5770b3934ae2c68d2a9df70a0414282451df30ec415e4dbd808e36f277bc43d1c493bd614480889de7083429d4ef19dc6347a777c29d05013bb6229818501413bae077863101e13ba60ce84591bf93b9e05d845b0f9a065c6fe4ee58176016c6e0c45b1b81378e22d8de29dc71c2437e80889dc316142c186089dbf08342ad4edd804201ca70fc47307fa387c0794edb8b0a160c75a4ed9856e0a1a767c3f5087210da1b9c4c906e6056a6e6c04b1b9903e621c80f89caf114c76740f98aa2395a079c0f9003203ca76bc58705013b5609f82009da7131c3044ed1856e353a741c1911d05373e0258dce9d9f061404e4ecd887a00ec06080929d970d6413b4ec98e121bf40454ec78df60232762c04d0aa2102a358c3b50cd21ac2761c423085e16ba760c7bb0ead3afe056806106653af62c085df0b5d3a1e22a8e869d7704f40394eb981a6053275bc4590a093ad623c847f0c113ace25e814c9a3712e426d413b8276346a3bcc7791d631c140434eaf887215342d9862908153ab60208e9a8ff71c8c3fd86929d571a7c27f4ea98666043e085810f00553a9e383809c8e3f1c7c385809c9d4b0ca413b4ea38ce6168a750c0c51cba006c0474e9f8c5a157274ec01f00e934ae22b8d2a9d3712042024e998522027a74bc53d08e6102a74ac4350fa93a4e339859e9d23108c0484e8f827a01ea746c045011d07f629481fc9d17031469d4e899cc201ca743c0511a593a1606383e703ed3a0e0b48d469d0314942804e7f8bb6140c2b08487082139f625c87829cf70a446a64e79897a052a3fec7670ff939de20f84dc9ceb05a46cd4e7380360a02738c54b0aa61822737c4c50fa939b631085330aad39ae34f86ec825304a43f4430580920c12731c71b097a398c0a44e698e3612f40a68e63802a1d6272dc03f04de01ca724c0c71c9138be1eb8e629c5300bc0434ddb80a20272098c28d1be504960928131066536ee028809e9b5710bc1404d9b81b603c26b7c0890002027a687c2931a3d1fde0c287b10fdf003404e47ed804a03ba3f5c577052617023f4c26b04e60cca3f0c0510df61c1c04f47d78c86343a17dc61305f51a8622d86a08fab115c6ed47d388ae38a23e7c63b1b351ec60418daa8acf18e42b345698c7215a22b2c6390ac90ffe1f683fe891318ec244464b8c6a192a323c6350c8d192631a8648891718ec24546938c6e1a4a34ac6370d291a3e31b868e8d2f18dc34b46918c6e1a42208c3ef0821053e041814e828f020c0a3414d810605320a5c0830295052604181488143020405042f985d20be217fc2e905fd026e040809a813b020404e408780fe021a045c07f0115023603f808c8f5738bc3b9c4431add1d9e3b987668e331dcc38c477f8fc21dfa3aac7e10ea91da63f087b08e431da4390470f8ed21c3a210c7eb08411cb63f5872c8f2f1eac3cb47b38f9e1eca3e4c7ef0fa51ebe3f787ec8f431fbc3d7475f8fde1d7a39cc7f70e711d663f487588f1f1fa43e447818fd21e822f8c7d70be11dfe3ea85f088c71e3c23144218efe10823bec78108411d663be8420862f1d6418b47578eae0c5a3aac755062d1d4e3a983169a3f113c0408d1e9b3b0fd46dd4d538c8236726a1c63f1aa5141e1fa85069a2318fc6a1427d8c8209f2354c63f0d51) (ReplayFast.packedGroup 6 0x424e02f805d02761fa403d509186f20dfc0fb508f86ca0a7c13f508d8b0e0d94141508b807a3652844c2931a71421e14687d9a0721f648254e9180b602ec6ca4e0180b600ec0488e9108463802842c7df0ec1420e21680aca103176427a507f80a23c1a83ec4b909b9388e1fb8e228b3b38546dc84db083e167281ed03d1a3d41ee1f784b908961d6283cc4f90d593d962628f649d8b10e476244f38306114c28884b909e54176229809c9e3f12e478f47fd851202322ecc3a10cb60d843fe86908ba7176421785d2836b41740da8d18a0ef036c0aa50758ab610e42ab507389261402838c6af1ace0ebc1c6506f8546380a836c61b05f91fce30a87f2a0d70d1432347f38b321fca834c3450c95359607e833f1aca3dfa833c75d1aad41960348264a0c708f413050618c320bfa82fc61905f9417630982fe9f0736b47c1505b8cae36ba82cc3b90d5d415e35c86938caa1a4a80bc4491a9335247144f7b8c1a3dea6d4c4bd202e36a404550558cb61a4a0a4d05502911d5602a80570ea9415620d809ca0a7178c34185b08e6736b43995051903200aa7d5c3b71f55369601e8da4a09f1a8c0cf8504a057188432844f3a05613ca826c3570665412e0b3808a9f1f0adc7c7414782fa058405087090dfa1c740438005028d412601f830104e208ba823c03b01824082822c2c9067a0b2a77ac0351de9410e1998e5306ca09fa820c25f05120b3281fc36902a93e460b78f90a07b0a44701503b9d0e0a4c39e4fd788a63f5a39ec73d059140e628d845ea06f10cc2ed4eb986be3ae281ac58d0bb5379601f8de4a067031c7474e3b9c761372818c433005538fe00b8e3ea05f00fc6e9502d8a6615aa815c7a70e1e0272814c02502b5409e0bd81170a1607fa812c4bd02fa052a811c15d004a09fa0c9c19303ed40860bb808ea03f0c1c117501d898a1cae22b872a9beb05bc6fa501b82ea0f841c8420584d20814117501981b2049c07a501782ca052280ac5871ff5404e2a785490c114046286900f888a117a806c447088a33127b7c4271edd402e19d82fe8eb70bac1cf875aa01308fc803430580920c1c11a802505e6081418250078a5e159a802c44708bd400e69f81eb1ded40061b482829c5b13241b68e2c9e871fe43494dab81720a847a18093002e006c6d580ae9e870a8421184291ce63d0a04ac43d01293ffe25e816302913ff601d8ff29c1b3834700ce011f553fee103836905093fe614680889fef1074147859c9feb0a346f84eb182ce38ce26e8eb10f3d0c466d48086824738cc045411d8672047208dc1230622046a7f9c43b08093fc6197827a9fdf1fdc37d4fed834e05727f5c7e70c913fa66788fe7882633727f2c13709693f8e3eb84aa9fc3009400d80f49cb3012472c82369fbf09846c086489fbb081c11b4fdb82c23e4a716ce2d02b53f66020840a9faf06146ed4fd58c521a1a7e9c4f907761aba7e8c635068e03f43aa4fcf9ce201342054fcd95b6104c5614fcb97b2061460a4103820e040c0154fc7806e02227dfc449013d3ee6532841915653ebe15882b506651fde38d870708a61fda7cec5dd1ef13e5e321863d095d3d7e086802a8137014404d4f379b5a1ea2753c449014134663098f368fe7195c33b46f58dea1fca641c435085a3206320863f0ba131f621a8427012e316e00d828497ff012407747b19a321ec25e1ce6100f12dde00c801702291e2663a8789185e146c5bb87871ebd2dde63a8789185e146c7538e1519063f2a3c4cea70f123f1463184391902372c5ff84bd178605d45bb87010f3a31f426e867318b532162bb84470eb131f60ba8bc30f1231d428c8c5b990a04cc7df4bc382ea31d45e18dcb17fe3e5c5bb4bc3889211145e1819d18f92dde75387891f8a318c21c8c8108762ddc043808b005e0a3458d8c5b025e0f747d74f9782f612f47538c750df61bf4383871b0f0e0524006809d1786067463e850d08bd3a9e7e28c6308762ddc0b28f9c9a93014475386fa8f133f14631843b16ee109c3c48fb902be3e5c0b28d489f731e247e28c63087232047dc86731f8d3f262ce853d0811377e34f8dde99073f146318439190210ec5bb807f18ea108c37e871d010e022c00280090b2e3f245ff84bd02920534210817b02fa0d7c2238c8317853ee62858fb90f0e38547e5c4dd097a2ffc7e4c16f1f353f1e2918c849f73142c63a8f5f9f72117a6e5c16b1f351e2663e8fc518c610ec5bb878902be3e5c0b28c2f1b962ffa3c4c50b1f8a318c25c8c7508762ddc21c8c81088a1e2426e8fa100fe021c04580090b2e3d7c22f4fc59f6a31d27e1c28d0b3d3f060ba8fbf87c207ea7dec7ef02913eee0b284bd029138ce69a84da8f131e743c4845e990738cc6414fb9888631b27cecf9d17fd3ede142828107620ac41994f97884e057c0b18f969f6b104c6364fb3897211142104d4997fe35246174fb18892376a7d7c0c704013eb601b8f689a5301d403b82451a513eae03a8077048a3c82791c03b1e453ea634584f49b8b37140464fa785420f741724fa58b0e0a127d1c52907c208027d0c7d908bd04d609a8f9f860603ba7cec15f1f351c36381870d0112000404e4f9b8852109c1b4815b1f3300941424f979f222ffa7cac1651f2700dc0434e9180763a447064f9181b60da40ad4f23887a3c8a7c7c45b1c19))) (q (ReplayFast.packedGroup 6 0x43d60b081810a2d393e3398e4e8b7b18dc31c85bca0fb0c1c87a4f578aee3d5a182c1750609415e288907c85730a4469c41ab857206ac64e4f1b87c205ac0fd4e0b81b244a20d5c2b921e2435c0d5410b82160a1a188c16106223c5a6eec3691bed06ae15c81ab1885158e1fc8209005513ae17780f48357451c0d5813709d600dc7fc86fb057201fc2b18cf3199e15dc83d456389d6016c15c8ddd0ac639426eec4eb006e3fe437d871b051a016c15c873318ea0adc6ad8257043a004c1018f171bee0da460f47338a8231d22b1c0371ff21bec38d805b15b62b5c2b1826904e2068460f816102960d7c6ee4563807e01e20d5c4eb228e019c15c80850356333c67484591c160a442b182b719e5158e01b8ff90e061e943a087c5051a15dc2268f1b0b823f0c82282cb0b7e0b2482b85630e66098a7adc5231eb506ae8a3817b09d600dc7fc86fb0e360a3415c914904ae2b6c6748ad70356069c0d68c1f221231d42a0821d00263eea8a4c05b1ab5451e15c8cf08ae309442b84f1782c23c5a5bbc49316ed44fe37e8787201d0ae615c8413192940862328494857313ac20c841305722cd481080bb027a44fc03d473f8e7e3fe289fc2570176016c01b8cdd051a3fe438187c50e820b2414880af08b631b478d8cdea143111c89f42b985723fde209841916690ae627580371fce3fe437e87870e061f1420990e3057231b42a08ff720710ae620980371ff21bf43c390e3201e335c22c8ac3157e016c3818741051a021401f91471c160a4485082c9088e095c66f82b900f1451e5618abf00b606ac0d691091ab545161448c6ea2870d24199513d9f661e1a810c03f1d2113ae89e804309d6408489e514188b2067405941599ff60da40b5843502b144f689e8b9ca27f15dc2df513d89d643fc0219021816e408289dc6430c7e140a89cc175060e03ca89bc63d096544d60bc8307203e44ce0128bfea26315dc2268758a25f15dc2268420a25b0ebc357512788f6449a895c181097e13d2894c0db0365449e06e8f02a24b036482151239ca60a02890c48f1d55445e0419116a23f15dc2cf511d8a7a431a88dc1791d1940d622d863f0c820adc81a51198d12176a0a7c02501a6053a88bc4bd190944563e285a2985f150461740df81be00aa889c0051ffd444601d80b5221f05e4047510d85de0bcc2fd86070aaa08d2093c03d024e0364078510b80b63942884c27104d20cca883c16f02b544160828332a207081c80f5101805603647294153824e036408a410b8216054a6fcc4fd0dd513ae7e684ea829f37e40a750f9897a43e287fc413172513ae27590fd95ae104c55f50fb8a12127c28250f982c6136a15dc2bb035a344a15cc2bb05723c8228bc3c30a2e074287bc03d026e036c0b780f09c3b081c70e4f9b810612f481c8c850f0938761b4827e98fb0da40b88f9b18fa387404b47538ebe1d4a87ac0db02de2ffa85dc4c5217538361b4838c9c0336e478d44eb9c1a108c22c845b09d62e748788963816a00ec04944eb8bce0fb420c841321c62cd45c98cdd19ae337c02d80b50076380428a900500ea259c40f815f0f0a1e3408b849f190a162c0e784eb12c543ce2aa862f045d43be1b481b282a70ecc0a981b29c1b43bc5ce8e0d21e3333c20a8b38a1df10642098b351726383602d80b500763832876c05b007e371a3b3c22d0ecd34d601b816521d634d404650eb897a059426e50e9860e05d41ee8390a1cf109c21a85b0a1cb02fc154819b01552d0e28685191685313628685191899438e2098c3e9a37059c68d4977884625da870c4bd097230720a5c4bf0302052a86fc5870542400286ec2f505e2056a86dc52903f5436606d816f00920c1c07b4ed389923b4a86bc05b0176422a86ac5eb0b61403e28a900ea1a71bf486450d182d60644853c587214d433e0128154a19b161c2d950cb884e10d42d950c98f0e4042863c049060e3f72862cfa1010d430e22c819d0161430600e8029045d42fe22c80b2a17b0c0411850bb81b605722ffc5f50bfe156a75fc1971d7d42e63218111066542de2c382851fe63b7a733c4511ccd42d629e866f0b59064e06381928253031c0944f8d86723e32787c1631e1d39a60418e689cc7020c73150719b1a41c26b7c4491add35960e08d649b5305946d44f7d86723df20dac33b036942ce30a8d0aa04b058c812504f8a4e413a858c60f0c9104d601e8134836f0edc0db446387e2118a17dc2e905f5406601e9018840b00fc10250578736415a82ac3a120a9402e309900a9f0f0cec7c34f8587423e12781c4c11e0539be0ca8e6e9bcf11646f34ff38b0e3912779c0471fe525e62c78ef292ef10bc2d843098c120c2411b495f92ee257c3618978a15f031c1ee82e6a15b0eac15e50ab8b0e16c2854c4c51f2116e62dc84f4a14f0da47cc8154a14b3eb4851c6fd21431e1c81c418f81b60d9c1ee81691f220da421a9077050a0e1c141818f0042006c181865ea13f143c7d44f9f88e6426209cc1391f3d4276317855495ab2b542098abca07f05ec81f4193807a422c0978169025238bc0c94d9b807a366a84dc2a32001426601e812f1ce90bb617682eb1d651e4e3c985d0a12f0a44800501f8092407a84ac51908bd3a6e0258e9a9a7b10ec69e50938a36136a78dc28b1e350d9e0b583668253424c03a812900ed) (q (ReplayFast.packedGroup 6 0x47bc37d870723d2027a8f7ca5b1c52057c8eb51ed9d1e296a8f5c29104fd47a614891e785e60bc413f51c394b6012c8e15175807a45d26c8c04302e636428bac2ef05ea04bc8ba4d9185de0bd46c851e5889236ea698c03d1a61065626282f105ea06528f1c4571c4d350621e80b71a8102560bb8094a3c3097c69c51df825e13aa8eec0bd0355475e17882ef23ad01f6060843b02ee01f28edc4731ff9470e09791c2a3b3022c0af8d30a3af0f741c34195832a05728e9c2bd1fbd473617882f5032205ac0aa4ae79f4a2b9a52dd1c514b53b6617982f11db135be3c387850dfa1c1c6b74a5b94b6381e15f8d3c9a27116c6898e0701614716192832306320c9c87e8abf1566105c851915ca1bb01348e24a698076181c2fd82f305de29a280bc0930852391269ec32506460bcc178827f050a163415e4ac58aae1f2a54cc6070bf60bcc17780451a7a29a62aa823694b72aa45348a991f4a296a023c3f5008e371a52dca5b14fd2a362408ef294b711248e68a8d02c2405c8e98ac514b6021c00090dc958b44fc56251d59a3a3e4a562cac5051e2a7a8e9c449239a2a3402c91d19e0243760028f0ea02f2a348e681610892022c86e86fa94b72a340be91cd02c21bec3838f3d202e296a546ca8d02de3d228e6ca75239a47447a48a8ca3a305c454651cda39a29d28e7c09d0e0e1e142249038a39b05f422480430a36058c25e90dd0e4a1e640e784db022e11cc27551cb889205f46ed91c98e0e1e1481c51c78f0a40128a7c2f305e2453a86ec7070e361fba7a4c323064e0bc417a81551e9243727a6cf4d0df5471617982ef0aa208da8d9c17b21753e9617982f11f49463e1488df6a27f09bc8c74a6995322aa48d9913f14d1470e24084eaa37b0c941918319064e10648ae513f85e60bc48de50f182c244fc7144a69817a29a48788a5aa3830ab422d85810bbe17528dfc16f01ed46f61568df6a37746cc8dbc32506460c64193915ca367105c55f50a380b6466a599c03d026e13aa582d1a323662ccc5c98447017a428c0b390390f0e1e146fa86fd160a46dc04351b5851e3dd43978efc966746cc8d18b930aee02f403f90a31666403c3c386fd02ce46d47d9400b8016004464251b98e4a073a883c0db06da441a851c44721463daa8dbc009222d46d60048086a367468c66751b18c5e18228d2c51119dd468e87880bd1622105c62190f19b56469422683ef017a43c48d18af91e2201fc28d8b45200a15dc7cd878520f62c246fa8b3ea35f1c1404550f1a34a02f48d790f08abf09f4816855f046546966d5841723623c448d251b1973a0a84861816719e200bc03f83ef010e1bec89884bd183d1fb63f6901ea31308348c4510f8086443a8d7c413165946b62398ef2a1e343c465d51ab8a0a125c28451a9834e02ca8c6d18d0dfd38d622c81a71c69469e2c38ece9c2f0da4800827f085e385a71ac2a106d238d405951a5997610548d1c0bd1671468606d91069c9f12f40b18e4ea33f0104748519d8f7e3bf28cdc3f50082371a8ccc36b1e5d465e0208128a32b010479080749133223c10a8898a3271f0477e51918826337a8c7c03f22d146363bb83fea1ff43fc5ce41f7832207da054c42d015205728c5c105036546262ad862f0c5a3f8205ec05b017a36928c3c21505f546167d080889ce7161c739518382ea0c1c1c34aff82ce2bfa8c0cf4902b51fbe0be87ef1ffd42de6e590b70b5d45fe6ae85d2a16f161c85b517d82ca1fda8bdc51f19c145e61698280a16f0da42d88685216d45de06d917582d203ba7a8c20d020a3d428b9c17d1ffd45c614f908ca2df0594584516d82ca30827d4c455097e06147d4516b83063cf2786c03d00ee3c3403d44eb85ea13aa8b4c2ef05e608ba8b1c459034e02b269bc58d1a6d45661379102a0530da4800827f086a40a28a1c2ef2285453e1518df69d57148c7554e138d3e0a8c70950c39f2210d4800459f8b3e435c8a541f782d607da7efc2f105e60a1a505cd731416287c35e8a1a9f4f02fc7d34a5f9572105452f43e3817e430c1548525033a44ec7b1806308b20f8a7b8c3451fbd0f8e0928ebf07c63dc2710c7991c410b8e1ee82e29eaf02fc15090c29eab02fc7aa4de39bc6008472e4f5587ba0a8417145a39eaa168a4a7c4530eb11cce339911e8b3f167c837894f0e66458c8ac8cf51eaa3a8a4a7d1630b260fec20984190ab23ed44a78b348b3f453c7478f5716723d5c8a7916322b200dc5f18cf50ce6167a7abc41319be458c01b8f570a7a111c20c914f22c645642c9803722be17945a480890e061bf43e28787223e117c36283dd1415445688a8702a29f458c8ac8593229e17942c983fb0ab2285c2a08b1b018e25428a7c419229d459e010801b00e9458e147817507ba45642c98fc5060e43a41c3866322c545963138686a2c70c1c0ba81331faa03ca8b0c37d0509457e137902ea2bb299c532833284cf099c14e82e2a2b718fc2e944d9897213620c7cf910862063a8a3c41f09b1167e6f98df10e061bec3e28707228e167a8acd14b018e0f9c2949157827a45560ba82009f6b15047da8732929f031c4a74e8f818e09bc74751538c7a18fc37751518bfa15528a7c73318ea33cc147914d8aee3d628a5cff721e13d5601b8f54a2931334802413b82763a228a3c5751cf636ea894c1671c9d) (ReplayFast.packedGroup 6 0xd343a98a1d13ee28845088a0912a618440f982e107d236cc1d68a2313ce196c4fa475389ae1d4a4fac3630ec21f7c4f1c3450c911d4e4f581f3094a11c41ba834d13ea283c50383450cae1d4c50986b5141a0d8c7c289e30286058c0b283ad035e2db46d583e8941b36043b04753894a0dd450382eb08e2283c31a89eb2302127c0d9823b141a278c1cf836302021d4a0d9c3af09f21ab426481b2944f13e429549f19f061f6a4f5d25f0dae1b9435984a508e20dd41c18a3f24c21f6c3ae8dad13d6135c52c89f1145127ae5218a270cb63e1482a83630286138c0d989ea947f295426b8a3ea4c312941c186e514821acc3224a418c221834520525f87021acc372838306ea11c436b89bf13ae276c4ec92290fb6183432249f18706196c1b18f8520aa050c27181b313e141a63ed9068a4b7483c6de8558a3e347c42ad523ba41e36f42ae4471a4b6495c07580e3060e1284074837524760e0c31791f90c7a0dd41778471080a38ac2ae525d875e1ab292dc2ef0706495c317863d23f203ac071830709424964074834d0cbf0eac91f865ea4b30fd41fc842508e21572368c3af0da20fa292bc0eb24ad26260b18988a4af03a42048509826e0a921eac3ad075e0f54284525587a232aa929c03b011d494637285eca49f48a43ed524d81a24774066524b851e2c6a51dc2891635272651d89c8849f492c105824f04fd3b4e76991a0a497082c8188284a49310c40155247a1fe2e22922d23107d1274e4e98b6702ce2fd2921c03f1c7e01da284c5090a55274e0b1816516d5273e21284330b6527264e989c909a2273a91cc42504850d8e1cf83628d2713a41d38692a06f10ac81b4d818fbe41a24a0c9410c222512055c05b0155185e308861713b929166d690548feb1fd432242639b020d1411e8262947b0b0491c4a3b9476134c26a8a3c947728ec26b8a44817302e406742098412182280bc045202d490621184270a0906ce0ec83ad036548fe1d5824f228548f64ec86b513b548ee2148282a47308f47b852378c7a18fc37342a5a2960a946588417197511c62d890e708e1460631f83af228505568c08154854b452c596424780c60a940554243848e090a3afc75f1aad482612280a5241136de6db84fea3e341d420251cf884617528ced117233946e60be87f723713b8e01b8ee31e0d4136224817d239d1f360c18f3a820f116c02d87cd00ea01dc8f88107209942e629c82809fcb0a8c7214243848600aa798cdad0d2938be2408fe49a67091415e4b7788b634ca135c13d206609cc1358b77033e066485c91370fd12dde819813d018e44ec0ff8e2f07ae01d45bb87e89a33184c68c8f310fb908862c38282843700c403540078442001c10d4d238bea348a617cc2f189d48d60c1817d184d48ce10a8b1aa41f05e4907523186520c6c13a4f1587ea3d0478a4f6f9e823dba917c199033e4422916c58108ae3b3a915c1911bf9471e64291c6a4531d748f75193a32640128dac5412369489e012815ca20f47b40b28fee879f091488343cb85de0d2c199430d879e0c341e5442d885a10bc336518d8c26352e6cc8d18946f28dc6a5918d147148967838f61201d47f612f8b1a87cb14a41f24a378d1228da518c6bd1461313628d8c4c8fd711543f551f986aa47f28ebc17723ad2a6669f8a988c3b18748fc51ef874247ba8efc03d23bd054e02e8152a137163484d41b7820a06da548ca5b152139fe22b8e7e9c3f00e470f52238cca10da8e4c6fd1de944c622191c91a1d142624f8508a10713140d3872a9d07016c05d819121063a0a73ac04b0266120473a50bb818a05cc021808e9dab114c04087070eb2004478343e587ca3b526efc3ef22610dbe22b8dde835306a41b790ba8247048c38184730f8a3f2285fc2b7034e42fa910c0b51a75487e8ee921d816a34fa3f7c7870fde1e124c4c17d131102e605c81aaa2931e1c8a4477d8aee1df477e46058c0a155a7e1c5771f85486e2a58eb4a3e70a3c2bb91f29e77115479d5219808201d28a2c28d22893a7600c8e9ca42f00d4044521586ee0a12909c5cd07721aaa908cfcb19ad2dee5bd8cc6946f352c8c68a36a4130edc15e518d8d7a463251bc6b5146d46363618a58a20f0edc85c4a318d6a1aec5184f2d806e46340464b7b851e0a3462a4779806e1de41ff4b6f998e2dec1458b6e8e7b1cf404f471985a61c623cfcd1b02ce3cb43cf80010e0a3da2264c4c9220d31d60208e31080a18b49044c6d88ae176c2ea869f0bd9318e0d580ca963731d47e2878998c631b43c48b1aa12f1c1c84b8d1ea41f010c6df47ef8e3a1c1c3f7516380b6458a906c03707da01fc25e87590df647b2905c5872413163c2ab4093803a024a58dc4171635481e0d385049c27115c7094e6b8a4e39aa902c6831f39480e146904b0e061c043e2879d1d26107c8944b1b9d5a2c6a708c0b71c2148060b28e28a3ff05c471250bf80b642fa29cc24d0a7215ba73bc17d1e79168604587030e021f143ce8e770b41440610391009fd703f43ad8feaa3fb1b8c6cb51fb85fe3dcc13151f986720bfa8fbc04912bb0c1c11b4107820a041c05645838d6a257229dc5830a753a663838e98a3eb15dc14691f38ce637428f8c0af076e02b28f7c65b06c147b60b28086a0bb014482e51e994fe47b4224832506460c64193915d00a2)))) (q (q (ReplayFast.packedGroup 6 0x161c21e84369377195c1b149a9848a26a413d4309809a39c418449b985020a0c106836b1d6926de0898152935f0a344d78c4e936b440c06c9108936716441b58e44935f0a244d789b30aa22c6a4d9cc3b21c6310a4d8c08513a526be14490c7163526b61b48285041a3b4a125c24b057926ae3e5921b1de5170e22982930d16170a4d4c31b057926862668fc2933f10f44b147c389723a8c339850f1ece1f0a374c3df0dd1267624981ae93370a3c6f949979f5602b24cac4570bba389a4a7c081129d02460228090930f012488041bf837e3dfa0e3c1c71ef5251e1a0861103823df46b582fc928b0d546cb4941876e3aa249fc3b7220918760e683c8823b18746b5811c927b01041218dd8823301a408c411382263d7a49dc10300dd1f8607f811e891703fc230848b1ada047a3e4c61b042a47ea3d0c44721291e3e18380f48c2f15dc22a87828aaf43f455983279552155c023d1c30f1e011c05e807f006a185c5448165097a453c5738adf15720a3c193461794fa0bc48ba8a9115723da437d87070c2e3cf48d98ace8e8711cc6ce46178e0e1e8478342f585e20bd42628fec864f377c76340659a3a4172023c74314e636ac023843b064a0c9c79c80648bf70a848f3452d864a0c6413d910c85e714f48ce424f9f4a093c30085e6849f093c56b91d714b5093e1798b1b049e2b9c1478a7485e73e9430385fb05e60bc417786170aaa14b4118461785e60bc430b47b7805e3742127c24f238a2b5a30bc04d0c2d1e3e89f8aa28cb31f846f94617a2d214b6169827e849f2b5c296824f1f7114b629686170cb21d0e573859314b6181c2fd8a75018a2a645624659a3d22c6a296c24f0a5a111c192832306320bcc19382f10cb2485c37d870714fe45748f58dba8cb3296c30b8e8b14e9093e29686170cb21d0c1278a7514fe00d40208ae705e60bc404487030df61f143838efd0a7a38c42148dc9009e3efc1488286849f0104573878f00fe47a412787030df61bf43e28787223e40142668ddf153d1e3e89f8a6a8e87196430b8ab315ce296c2cf8a748cb3364452d452d8a5a2baa2dec29308aa1cf2276c4470aee1efc3c785bd0f8e1d0c38382930fd634b405082cb208a0e6c00584ed0eaa19647a147a1809e466a3b1c4470aee16f438382930fd634b405082cb208a19541cd800b09da1d547a1475f8a5e1edc3d085448e770bbc17a8d308e6f0bc417783e107151bde3e4876d0619185e2968ae70b26179a296c52d0aaf46ec56b452d8c2e14b47d28abf0c0e17ec37b841315522acc3e5913f0aad1bde8a78aa68c2f185c04c8e068cbf20a432dc6bd1049185e76c8a7e8a5b3b6453f8ad70a5a29d417982f105ea296c6fb8291157e43f468f8ab30e1204f437e808b02be3732296ca7515ce2b5c76c861705e60bc45328a7f0262014429686fa8c2f453c55446019db234f22a6d1dd21462aba296c707231e3efa238c7c108bd093e52d82ef05ea4762074c4fd0776044435686010929038e2a68f1480df495c238806f01d203ac0718307049e0f5632184aa852f292435a8a4a849f18bc1ba824f22860eac14b43d180be01da1a6c0371b4e0ffa116c22d044e18bc1778767206249241304297a4160a0a130c66d1c4501be09b826124ae01bc07180e90452129414b9239080a156214bc34d00de495c11481f313d649141e882cf01d20dd413084a50c5e450c2fe829684c30e0c0f9834d24ae27ac03782290366439c4bb837507aa0fa4167822083670b7475283e880df0d340f989eb00de1d4c0d98375044106ce074834d03e612944f5806f0ea60c1c92b862f06ea38ac14b406fa4ae07cc1c18375070218bc037830704c217f491d81b30aad098607182ef069a0e0c92b862f094a0c1c24f80e924b2197c130429987ea10942d8855c852f0a0c2ae84290809098603781f324ae0e041ba83830c5e0c1c92d81b31c56155a0d9d0e72342274a037c06f03660e04238834d03e627ac4a9894483670e041a681f313d601bc3a9899907060e040f9834d13d601bc3a989d907060e0423881f3094a0d344f583ab07d21d4c1ba81b3053a46020d9c297247a41ac4df87dd13b60e843af406f870201bc4ca8383070226e41ba89af0cae11c44db860d03e627ac1a689e30fb61d740d982bf07d20e4c1b041b3894a0e044d88471136e0e0c4dc860d13c61f743d78d8b0fc61cdc3ed8d55068a18d41ba89af0cae0bac4f592570c5e0a646c18261041e127c4d984610dee11dc29683fb082a15743e78593130e19dc0d986b513750a661c18381137208ec11f9181136a26ec32086b524aa450a037c65b13d61294238838106ea0e0c1a6806e852f185c30689ca80df01bc49d8947128225144d4893e80df07cc49e83e907260ebc4d0806f0582266c4cb899f133a17642db85ea80df2684655899d13ba27044cd8d59047a1d8c39d8297053202642db80cf019a17a40378dbe933b26ac4ce86b5133d26ae4d589c31396277c30b924f13c526ae30686b5138a26a64f190851ab126864eb8999247a0b04655493d85c224f24c9c7db13c524f64eb89d9133229044f187db0eba35644df465b93d611c41c0837507060d3432d893d13260b844d3499383e6264c4d089ab13520fa41d789ad0d6a48a4834495387560b541f4475387560b5c1f4465b93d6129423883750706) (q (ReplayFast.packedGroup 6 0x55c5c48c0f0a32059442a432182920fd4163918f075643545598ab50642095c8358a09104e208c2e688290d6a20941aa83e907ea00740118ebb054943561fa8ab3156a41ac2198425141243528ced19d2366245435a8912a3671aec3608932a33b24bc49886b7122146361ba82849a6321ac42a88cf1a6220ea886c2bd05010b1e8c682c70642095c835814907ea224c16088a511ca093c55a8a09139e23a488688e70d6a4674475457387f215ca8c6d06b11330fd464642139132084410988be858f41ac1fa82c7191946068c089330d7e244a8c0c6c50d722452163c14906420b148c083bd20d6463416387c9233a41a28cdd19b125e1b1c48942c7a31a052419082c7058a46048dd889f0d8a46ca8ddc433084a16c28d9d1b309520d6c4548d970bea484a8d9cd730642095c1fa801d004646842518079107601a459651a1803a009c07a519d8b9a17aa8c6c14906420b1c8c0801d004e46348c28d73113e1b1435c8915094612a407a518d8d7a22828c2c9310d7224ba87dc14911d2239c35a86c111d63f4c46f4dd586f20a12190cdd50642460487d83bd20cd43ee0a4906921f62212833c88506a22392190c3f515662ad45049185139e0c841abd02b22190c860a4906b07ea32346ea9067139e0cd418e8ab307f20fdc871834b06ae46348ce88e70c1a1ad436088eb11be0e246b38d5d0cd213dc316832111ba236c0338460a33b0fd41e186c3233630ec1c881eb1049419e1fa888911d20d641a583c3125e30ec41386c720ce0e428cdc6c30d8a24428c6c8410d8620da8c2cdd506a20d5444381492302222435a888b06920fd4014801d139e08bc2ff915da426463a6eac3f515662ad45048433084a16c48c68dd50b9a463a6ead185231a457481b871907ea2acc55a843308620fdc4e78dd5202528463369013142146161fa8ab3156a0524444918521c6365c3108a10a30b46140a4918d231e173444586b710fe07d4403518f886600a4140518da0d617aa8c2d06b07ea32340a48c3b078621ec1f48753211945761fc8d53110a46041fa8ab3156a05248ae8d75142146061fa8ab3156a28228bcc5c70ad545761fc915d0ad545a61fc89171aa622028aec3f91aa6171c44388890d6a222a87dc35921f5451e31f865d1c45418619b9060a2873c2c1a887530bb544fe1ba8ff2871f3c2c0f4838ea26f07d4754432184f209ec19090128f931f2445250e3a1c62222886c3f907ea00a400e8f8b220b18842ad510187ea2ad27b9c029003a3dca87dc433084a358c6cb86210b5541ae1fa8ab5086600a4835917921f542168428924a1f710cc83583f50052007401182a500ee0b6414050e390f61b0c443508592461b0c471506b857e155c50e5069925624a436188e4a0c7418c487506783d6244a831c92b0d8224a282ac92d0d7224aa81dc1831dfd40c6014801d0046009c8285027803a008c21580a5132d406e218842b21f5070e0e1886b039a21927fac37f05093fb678e88da8387070c0e088de9efb10cc7be4aa78a362a9a7dcc425003a025a7d5c7ef2071024e212809282db0fd4152414987ea332c67a841319c1003e009800f0e361c1c0a440e38872038a047c16d011d3e1607f83471b0a191a63ac42918e91986330811a9f07161c1b4922705093df601482848fdb012418381750fd93dce8158f8a9e8b3d146ad414982fa05227b3c2511ad217427afc4c32025286e31e84aa942b286c50f86bb14293d0e51f8439080d3c56129856e85570aac1b7473f88b60adc0d245bd851a16f414980010e7d3a4e6dc8e150a3219cc8a38e92927f0d5c49f4f0b86a20b746d944ed89da447a779c20720911f8631085548f9322cc36188b081bf017406f474d868e36143c842ff898a116490341198672186c10a82ff0f921d3418a86f302311e46308864888ef03f41cc875088c311843f0879108ed3aa61d582cf07d1372630c821105fe3dcc6e44d71867218646b84ea58dea0bfa735c3951aad38e631884b49c4f0d046cc4e078a5235ca132c23f04c9372616090629b6b18848fc45d78bae35b26d3c6231289364631d83170f2e12326c5c34721611d960a28764834b06940594d8180d21f226b6c33920bd34c60a28d309ad700946fb4d2783de349a698c0fd0ec92db607e875a8baf419c3a242518ba209442eb4adf887215442d74ac59e5238e255cc43908092abe29c856f07f200aa553c4490fde117a535c397047a0cf47854a458ce6146453547a9948a1ea254fc4ad1b6a12ca54cc643226d11c628c84711d4529f63418307203524fe122893e8d0b06740fd42098cfa1a14762855108fa08248fb4a7388924612535cff5149d29664d9901294ab291c52486c3145929467d08ef4949f3e847fc4a4387c239aa520cff91a3a34b2519ca4f14a21b0c5194a3f9e8248b2514c1791c49288e1a48351046928862198029242928762198425141216c2509c37b0509284650489ce941f0cec8c64a0d8cf219fc7114a098cfa1a147114a0784160abc76b49f7887a161c2d98ef706fe3fca4fac1711b7927ae194831b04f5279e6a682d1220501b603689b50455278e08484948ecb0e7c6d7818b0e471c8c3b249df872e3dea4eec16b214d09ae292826a8f7f0a3477e87bf0f8e1c1c3828d2d00023fe24e5c29f1dad2716145825f2075270e813821a9383) (ReplayFast.packedGroup 6 0x7d41f442c78d120df416382ef0d890b1e0a482c70eb6128c47a8093118612742548903107e14bc19c902b1aea22144908069081a122a3adc92b0d6e243a163c357058e0d5c127837d0d12052435b875b12161b1425484a323411d6e0a486b706fa46143ad8da711dd1d6e127837d0d121b1425188bb0eb6085c44a475b803a0d5c014823716351b1631e84330862189471183750cd90df634481c1012605241be84a311b60d5c78e41c1812605241de81c10d121ae41be8dff09460d5c1b0c8f907fa24720e0c1c1126605241b0919b077a24bc1a086c5123a24bc049814907fa23e485887db0fce1ed46aa87911fa621cc79a88d70eb6125c483475b8c6a04043ad856d82920fe411d856d210a090420687c9091a138c82c4791a0d216dc2e685c70f9242141208d088d8b463c0a483bd06c20704499906921e642148cd892f06821b14871874b0772173490986af1fa619a427184f710e6235c483839905d610340808d908e9741a411f823d210a15cc3e446c5829241a41fc8d53210a1b14120855d0f911b16497814907f2354c84287910e961b1447c474b8c2219243ed87b51aaa127c483840d0ad21f3c2db874a8f2324bc31a88430d8a23e43c887e7096213dc0748d6710e62db446b46c587f20fd4316855b041e08a417d88c686c30d5c0e082c79ae624740498029003a0ff447c86230ca208d486a41c182921b141b081c110fa460416392130bea194443f487d83820d8404984a306ae35842b98ff5093a0ee42e692131fa61abc2fa866909c612a4328915d073246ec43e88f3107223b482a88cca3770ff44408917107a23fc4689055867a08fc07f840d05d636426b0c35714d714bc04941c186c2024c0e08d610946415453583571fe929ae049849d23763f4c25483570a5e171c8eb83fd1156220448b883d11fe29ac46851d7914e21f4479883911da2334535c2c50c7201a407f8a6aa0ab024c8158ff520f217d43284ff5923e0ff447d4d6182921b140498d6110fd07061b081490d8a07047fa887f90fe0d5c4854a6b85d629aa43fc53d10fe00a400e8d73046a48cc45e4ff582921b140498d61a0561944485862307fa23ba0e0cff5038121be03c914a83830d840a483f907ee4154457886f094612741cb88f5120618ec8c289192056188444284a91aba0cf411e82c5107e234c0e082eb08ee35828c2c3fd01253fd61b0809309463fd48159185238b204c8e1c3fd1035461616f89cf0bd93fd600e80231fea05b28bcc8ab07fa229a8aec86d07fa219a1b0c1490d860ef48348dff06c22354391c66922b90d861af8f7c831b06342e385cd210a09043e4418d8476052483483f90ada4214120823f0f92438c1dc905905a6138c15e8099031a1c8c1b05079877641e27fac4a900f114be48c83fd11e90df68c088eb11d21adc46f409386fa024c297815f01ef007401380f7094e03ba1becd7301250b1e49586c5121d024e7be852f02be0b1c0a4801d004e3fd4049837d1bfd024e0a480931fea14bc0af82c7003a009c47388eb0d6a23a41bec66306f93fd6334852f02be0b1c00e80271fea0df61be8fd501ed3fd621980290cd20ed4355823901260b1c0a485ed20d13dce252883682b700d453941578862009c0ad91bb02ad37fe8c286c30d7a24ca68bc63f0cba093c7114c6587f20fd484e47e187f20fd43f0494792161b1c48d46cb87721734699452f8d9614bc2198093128e186c474452f928e14ba509c40d124114be219852f0d96186e0148ff48a5f14bc30d474b9fa621ca30dc149125e1af4499809320d210cc01482810abb10cc01492130cd20a122a2c3f907ea1572297c029003a14bc7b98d73046d14be36582c707f20fd42a2852f0abb18842ae4545886600a4509452f98ca247444f84330052231c30d8d0d042e1d2c3d9892b050215cc492852f0a89319616384330052187c343866305091b2e04982c70292213c365885b18ca1b1435f885d10be187c32e868698cb1b2c42d88550952009c00e84a301e1251e163814907ea19cc66346cb8126213c163814906821b0c36386bd10ba215442f86cb1a2e18a4315884710a2212c4a3882b18ca14ac27184f71bfe214a632c85503e2200a5bdc929125a1ad44954b6f8292007401380ef01ee07cc253906286f310cc0148dd48643085c17d411d81fa0472049c2c718ca024c1ee85ec812710cc014921518ca10cc0149179058e0fd46328b7b0642024c0a4843310122dbc722837506f200740138825104e1ad441480ef06a636ca8ddc4f91acd3196190882296f7251431083551ac635cc1908093058e10cc1fa8029003a08dc8dd8c6505020b5c5b7cb7b16dd3196049892b123200a400e823708660fd42cc8b8b18ca084c1448217191e21e41678280a3770c8440451b3886600a48bcc2d7050143ce1fc9178a1ab222448e9233118d41ae48c8599125536fe1fc83f500520074879855890930524219802905020a144a985cd06f20d548ce4321858e10c421283f5003a009c663832107ba07a40ee8c8d02ae303c04b8b89051a0594424432187ea0b1c6638a21086610941fa801d012e2e241908849051a0a3c6468b1b05aa3532190c3f502ce30ea163c14907ea41ac163918f07560c846938cbb1b7e0fa41a48a211d77007401380ee9b7f0fd4218801d004e07a40ee81f51b7e))) (q (q (ReplayFast.packedGroup 6 0x1d4c3368261116a388c1f4823d06620afc03787ad108901a612781d901d2046408e8093017224c47fa891f111618340f38753116a08f403488c90c621294130884507d20afc3d64069842a01a40f6c4a5108901a66c5806904c5079e48f888b005200741a48a232466232205cc1ed003a008c074811903b2079c1a98079012607cc06889cf017107ce0f38349104a201c40d9187101907b68d980e883cf00740118db305c2079603b816c83b7084c4408879042e21da0ecc0e91b4e076408c80e906aa047449686d10c7a0afc2ab8a1d005229ac2a2902b203d0766074835501d204643a9918e837b0b844034157847a08fc45640e9823a070404988eb01d222e40ab88e506ae43cc0f288e111c620dc19c83fd11b6188c328887b047e36020abc1490382046447386c111be055c295418d830a2fd20abc1c10292239c36088df01d222e430c811d11d6138c27b84f911ba21940ab88370382239c174833b031a232c0de87970fca3e1a0dec1c111ce040431a814920d20474475848d081a238c7f585c70ad9063608081c111ce18d40a49069023a23ac1fc83f70cd2357479a92130b6e171c3e49085074609043ab83170f761e5c684848911c218b446d415783820474475814911ce1b0446f84f711ba13e4432810109c603a445c833b094a1d3c46d40e9823a0704475863f02920fe41fb82ef1ae6239c30686c111be055c42781d91c46357432988cb01d223740ed84e309f221940c68363020206f43b088370f2a129424488da83b7070408c8d7311ce0524360852b11bd03a61fb83f9023a070447581d91aba35cc473860d02921b0446f8157109e03a424f8865031a06f441b41d9838235cc473860d02ae213c31884d711b5055e0e080ed11b6239c0a49069023a23ac04983f9003a0ff4470862f23e2083c114889321c628f43a588a51ee2173415f85ea8233055c6b981c102ae07640ed88df03ca06ec08c41e586ae238404984a707fa236a08cc8b9106e04640f0c4d111b504661ab88e10c46194443d80690231076e0e081d9091607640e081570946236c26b884e83b3055c0ec81f503c2076c30185251a21078608e882883b70f4c0f68027094607cc0fa81e106aa18f4011849d022a0ccc11d81e5101e35cc0ed41e5886600a47db8f3483b7076c42584d71175076e17581e509ae20e443381db11d9079617588471056214c0edc39f067203f46b6863b1a4907660ec811d086600a414283770e46217c26a891483b310cc014828506ee10cc014918d16dd0756218842b033241ca0abc14903ca055c0ea81d90d8204741c0903083ab0b840fa906282af07940a481d90d8218d408e81c107f20fd4011906911d6237c0ed8837068e079c46582eb047243ec0ea83bb09f241e40ef85b70b9a171c2ef8de102ae06e42fa87c9210a155407d839d048223843ab87bb1a1108e60e081d902921b0446f856903cf04740e0863711d5076e0a481d90d82070446f811d11d607940dd84330052076c0f3818d04723cd20f2c14903b21b0408e81c103ca23ac46f86130c6f14946b346138292076436081c103ca237c30981df1021184e0e081e50292076436088df0ad306ec0c6848b83d620420c6c1c110ca232c32b81490d82237c42783630ec2135c46d8f73073e0bac08e81c111d6052483480fd031a3f420f2c14903b21b040dd811d00520074011802703ca057c1c0919d20c641441d781dd1a4e21ac41d8723119e0bac32b839f137634c43b084e31fa244b47c085cd121a0904454438182921b040f281bb03c207d40f98823100a20a440083810e46203a1c0c0fd075e208c1758657073e0d8c3b2876109c63f448968f810b9a2074120880a83cb07940f681f510050796014801d0046009c42a81e920a107660e084330052239c8c681c111ce231424581d903ca35b442041e59222070447381e50423135442d41d982920704473811d1262122c831843300521d143ae8211108207640f2887110b626ec46a82c78cd2484c1404211823a24c410880fd01fe21c40748904842323140dd8d70823b07040a48689058e46745bd811d0d6a239c1088381091707d4412438182921ad41be8f7d0752007401383e906ee0d4c0774211858e07040a4811d0d6a239c3448b7b233a10cc014834904221d4c1ba828686fb0b84412421182921ad40dd81e103e607b4438884110b603f4108837511a9084632a876509de241426b849711ed047610888f9038223a408e868901260fe41fa8023004e0ff448e862f07020df403783310ab60dd4116437d803a009c0784211858e070447481490d122dec10882e1104d08463448149058e2dec12781c111d204743188261233a0d2410883e884c310cc218832d07520982108c1f5104d0476163892f02921a245bd83f906fa354c492919d023a23e40e088e905ba0d44463861306760ba400e8023094a084411d824104f622cc89b807486fb047447c82c702921a248ce8093003a008c252886e842318dc25284970c92210c48387db01fe10343da87510d1a15a208ec8c7038223a40a482c70d122dec8ce821106fa0472108c8c71112122c108889e8917430458d411d838223a40a482c70d122dec127919d086610c41fb835105ba09dc107811d0bda0fa419683a9142104760dd81e103e621cc08e884286fb209c194831d05c2) (ReplayFast.packedGroup 6 0x52436481af1222244c1a0860d061a242c32383fd0fba1f9c47787470ee2085c4678d5d0c6222f48598896861b24440a486c9122618341a0863f0c8e1f743f387470ee2085c4678669068a417c45e41af861a06bc0e2849b10e10c360d781cd038a093c0f181490d920d0432587e70ee20c341bc848b09370eec31f90f3049e01d41fa8029003a008c6d0914b05be0b6403c82551e41122e1a0814908620fd42158501042e218c35885e11b410de6131849b10590c3612781e3035e07140a486c90956098c43984d110cd09961bc915c83c7466c8a384890c4e251c1fe88ef0d8e23da0d7c24f035e24441a081e304ca23bc30886490fce1dc4186919b0583189c8a3426592220d041fc83f7091218b48cd89131aba183446786471b0e085a0f1c9110682093c48583fd0c1e23bc244919b0582191c1898399072e1f6c43588a90f6a098c2b988fd1aa224320d7c24f035e466c36391470c52189c0e541af82921b240d78341062e0cdc4978841118a134407588f6835f0c340a486c90ede1f7c325892f0e6a01d48798923035e078c132888705be30d20f1c415187d06be03a81af110e08fc832884103c608420d7c07507ea0b7c6d0415182a206bc05282808747093c366848b03810de613184aa86af138c7f142018aae0afc1f441cb870223da03ac20103960d5c1bc88131046093c03a8629228e1294100865f02910d5e251835687030ff448d437988e6080404981cb06f212a41c091c486f3072c1bc849d070208048e180928703129410081490cb6208c03a862709ad0de6239820106ae12c216ec6270c5622fa100c1cb00ea1b7441141cb839601d4219861a839701d41d1868107460de40e582dd04022a4403a84310856451c40c882909ce0e046f58a9689cf0fe4269c3f71bad0e8e40c814906f2072c10082dd00ea129436384e707461afc5488075228e217c26988fa89cf052403a862909cd12961bc88108397072c1278822839700a4013801d0046414425284e702920de44088803039601d421883f907ee10ac6eb91471bd620a41c08133152d139e1bc881100ea1afc41184d79a2e20a2252c379102201d4340861f02921b1c412448d83562e12245c61f228d12263149146879b0fe41be856a8747187c412435781260d5c8e2438187460e021bcc37900e9079649685bb124101d603a801d004607921e3c4e309ca044448043ad899a10821d1c4e309ca044440a439f8b2634621cec433084a16c46df438189d220121bec433003a008c215802704a22abc2e84363918606d44944355911e06d444e435388660fe411e82290c5e0a621a2c3f907ee0bbc8d84343835632f203ac82300ea209a19ac31f1fe104461fb811109290c5e1a3833f11cd02b630c860d118901d605683f91aa6093c03a40af932e02ba174c3b11fe501d6344843307ea0074011842b103a05b403a82e9062e24fc2ed880b0b76055c6644317903a1a241fb88052036278c40a840d09de335a174c643102a103456142d38b760e920d9c245215902b603482d3015a01a417488290d9a1b4c0d982dd102206ec03486b3005200740118027104a414440583410c1a07140e583970c8e201440187db077604143ae81af0286054482d880e85bb00a400e8023004e0b72174c0ad105206cc03486cd104a20444ef880a815b20a42158023015a02bc127863f204e05b216ec81120a2073440042d791ce39ac46a42d38daa20a2160c341079a1dbc3ef86470c1a183c48e426383820fdc08884950a4637e20e0c1c100d223a208ec069023a24ca130c433084a0fe41fa8621048316c42aa423da0d6226a11cc4e71211085e1ca83c6842b0fe41fa910484270ebc130400f82c2003a0f9c43d0b65075629281d483db1adc34941e786aa1b420ecc2d1241106f68a7860080d319bc03441b385a61b2a0c9c1bb1609055e8c88cf282330fbc89740e9a2ea064a05cc3f91aa501a60a481d900d2418c8ce80e9023210cc01480b910923cd414240b9829207640348029003a008c01388250d824142059c1ab019d01a60ec8069125203a408e8069125a04640e08093003a008c30680b3057e02e40ab8885068a19243ed875d036622bc4a98077229506ce44d8dc91ab2230c1ba88d282af03a408c811d125a070430680b3057e02e421980291d520a0205cc3f906a6419c41f87ad047a08fc45785cf124102ce074811d125a0ebc08c81c107d20d2483388c31afe226a034c1d901d2046408e809307f2093c034835105ba3c2c6a98ea907d224c449388b5075a0ea413086350c1a090443a88d901663fd431888c906763fac0f640b385ba0d440d9854f0bd901a60ec80e9023201a40598887037a18346d9833506a60d2441788790c921f743a38d6c816743cc1d7863f049e024c014802301660d4c24f87531b66095415f82e106660414412860d094a055c05c8d55132502e66c18415102a20143e78812816743cc059884106860df46d9855d069222c44628dc9113902ce00e802300f210ac306834501720a4411e81e71b6607cc3d682c11012033c51380b283e70d2441a8dc91061079e15f82e10f5a200205cc60d01720afc16b8833115a08fc3d640b99b660d242ae88a31afe2232034c06903b20474498888b017223246bf88a0817304740ec89310c1a093c0748119086610c41a483750c5e)) (q (ReplayFast.packedGroup 6 0x241c24b89128287025c08e86b301ca041430786450fba1ebc8a586550cee164c7da8541028601d4014801d00e203ac11a41438c1e19143f286f30fb61ed403383f9003a008c03c8d5304de0c1c1b188351182179c1a385b7023e0c546844105a296019c08e86b3123624743068a0f117e03ac076883d10ae13547c2890b092e23fa080c101122a08e443a4101820221ac2728868820313a427788fc81cb040421984250b66025c7fa852f01ca040408e85e700ea0fe4014801d05be178c16c82330ad63fa40ab91791f6a16ec48b41018a5e04040a486dd049e0fe41fb83d51bad0406072852f012e3fd40e580750d661af47f682e10bd5039604b8ff5039610cc01480e50202041435e8dd511c1041608081cb01ca23c430885b70a5e025c7fa83f702921b7436f8fed06820e6c25586470fae1f6c2718f308203072c07288f10c22025c08e86b30fea14bc04b811d1fea0d8432a86b301ca16dc03a8691074a1a3c1cd83a71156138c470915d0dca06dc25a40e58b6e14bc04b8ff503960ff4072811d06c21acc32a85b50fb61ed46d68691074a0c4c4538d090ae623ca072c52f012e3fd40e58433005203946ea8fec81cb183c2db83f706821af41cd864702921f6c36e8dad06ae1a52056d1bd14bd025e056809701ca10cc21285ab01cf08f47f440e5812e02b487e84890a5d025e04b90fd0581025e0568929015a039404b80e720d206d41078433084a0fd42d8855881cf1b5c034892f0dae01a421984250b62040492e907901ce21ca080c3f907ea17d42aa40e7867610cc1fc84e309ee241c08082fb0e9e083c47c862d0531025e056906302921bc41f083df084a01d4219801d0b624934510809681cb02b446180ad0c5e10cc21283f907ea0902056c63f00ea093c05683af0daa0b84693814900d203941608843125e039c463834906ea0d146d988d70ca606ec0fa81dd03d2244c439885d01fa143c3b240e78daa093c160843300520b1c17b80750daa01a444f838f1afe2222072c0ad0daa01a403a82e1075e349c072889f108624bc48e83471b16183c3ee874701ce342c46340e7886600a48c640e5886600a46a18280815b093c05686d30382451c24482c10c56072c7f680e5117623c4190889481cb0d0430583fd05ba366432440ad8286093c0f081e301ca02b40738211068204146a588bc820b050c07280e7020a13544254105849e07840f1814301ca039c10883410c961f743a380ad05f9039e0a180e5049e07840f1863f07f20fdc0df81db1222231419b80e711aa35741da862d12360544082876f0e92343444e41519236093c0f081e302921b240d78075084a00a400e8399077e21c40e990cd046e30ba082c075086600a41e481c7037607144208871020a0542073c395042e246c19b80e720da21043a3876d038d085e1ca824f07f20fd41fb862d0c1217fc10790610e8e1db40e380e71081076e0a180e5015a093c0f081e30682191c0df814301ca093c0f081e30c7e0fe41fa83f70fba1f9c3a3877103b618b46ae86090bfe083c83088bd116e039c1ca81c71069076e3f387710fba1ebc3f187b303c20d040a180e5015a093c0f181490d9206bc03a82171c4e22fc16b86770bde150c0ed888f0586228c6e181d904ca218216bc5410b320d5210bc747121622f46868896837f07840a180e5037e093c0f184d11222283c45e41bf815a093c0f188f711760d046a540e58286093c0f081e301ca06fc07682d711ee0d04306821685af0e043088341042f191c3ed875d1cd60dec10b4265838a3dfa10bc8cd07fa23420e3c3170c3906fe0a18211049e07840f181490d9203940a183410c1a191c3f38771037e38e41fc83f71aba071a0dfc34101d6085c0df8264842f21441fe885681cb050c12781e103c618fc1a2866901ca08440e3821709a213540758850842f18341a08653119e21541ca86471ef61f6c3ae8db0838f085c467883b10aa0e540e3421789aa21344158395039a3dea108c2111221039612781e103c618fc1a286690286085c07288d5072a24444208317039a0f243b5875d05ad085e31f83450ca6093c0f183410c1a191c3ee87af0cee164c6324143849e07840f181490d9218fc49789130682192c3ed87e70eba1dc410b830d11ae0e541e481c510e60eec50788c7068a194c34d8142861b0524364863f0cd20d1450788c6842f093c0f181490d9224bc48983410c961f9c3b887dd0e8e1f6c3ae863f07f20fdc48e83fd11f2085c46386311aba182446b86530d361a740a1c3951b5e0f240a181bb038a0734439918b1085085e0a486c91a1a227a0f0c24f03c223a424482c11fd9078646f88e70d82078447085b50fba1d1c186849b042d0c3647083fd11b60fe41fb8d5d0c620c320f0c8df0d82183433783f907ee07820d7c24f07f20fdc0d788df11ce122c16081c111d21acc30681e18c8a1f743a3839f1aba18b40f0439f91d20704359839f0937134446d84d501da213a1cfc8cb0cae22e41cf88b907f20fd4268900b11b6083c74f448b835e239c12788e107fa236c24481c10d6616d43ee87af0936093c1fe88db0912070435985b50fba1d1c245449b849e12240e086b311d20fe41fb86311aba232c3f988928917093c24488e9061b22e419d90b31125085e45c88cb0cae402c2a08d18835f093c1fc83f703c6) (ReplayFast.packedGroup 6 0x2e41278069012601d421883f5003a008c2158151004e149c8278deb02da031c06081d5027a01e45c48c8d012e0a4403a815102da02ec0638027017201a4049843307f20fd400e802317a204f414980791992354c2ee8c6c812f095c8848d391635009e0a1815100d2024c294802702a2052424380b900d2024c1fc83f5003a008c65882a5081a04f425980790dc60e8c6a98101012e249a013c15100d20fd407d8027198503ee03485290125009e0a880b900d20fd41f583f70a1a1ffc47e849506560cbc01380fb198e15dc89e900481f716dc034809300ea0fd42f18899054a02ec5e882bd052622a2013c0b900d2024c1fa8027198e1774664402782a214341fb88fd092a04ac41d811110d60cbc07d87ff088a01a404986b307d6117c3c38785097210843c085790af613c41d386910ff21ee438a806907ea0074011802719622abc20b890d02420c3c2b240b987ea02e408ec067054902e605c811d093e20fc0348093017204741fb8523092a03ec08f86b3068e3614325411f823e24a20a8c06907ea30ea08ec11f023a12c41fa8508823f06fc05c8069012601d4219843107ea007401180270c7a193432784a9093a1b3c36d8e23054a0f341be866d00f206bc0da824503b20ec438b410582ce40ea05cc11d00d2024c0db81bf02a207043268e2301721a7410986ec81730fe408e81b7037e01a404981c10c9a388c08f856b035e10cc01483f7020a02e40da4105823a06dc0df8069012607043268e230c9e0fd41528075003a008c0828f2100f20b444d98276820b06fc08e81b700d2024c0e0864d1c460fe408f856b07ea0a9400e8023048a041403c41c187ea0a940348093023a06dc0df815100ea0fdc25584b50de21b9c3eb810900e201bc34d8e23073a18ca0dfc06907ea2aca0dbc643143506d60f288ae835f01a41fa8cc8820b0fd403484a1020a32c20a8c06909ce024a0a4c06907ea330a08ec11d00d210cc21283f5029218a431685ab047a331a0a4c3f500d22acc04983f907ee388c0a48d45198e375c11e414980d2024c21984250cf216c20a1c06907ea32ea08fc06901261a641be411d80d24402082ca13120503f6206840f09e503de26888e881df134441c40e780b213ca034c06901cd02e66ae8286815b09142ea4097878e2432034c0970c3e01a487e914680d3452c0568097003a008c034807906b2025c30f863d1c4619ec6cb4069827a01a2056c06900ea155c05680bb027a0afc1278325064610cc00e8023085601e405c85d123a5039e034817501ce07040b68069012e03dc7038d930c7a18941fc83f705de1824219843101fa19b41d9801d004604f403c80750176031c01380f1093203bc183863d0c4a0fe41fb82ef0c120d3c2198425085609dc716832f037103f607381c102da00740118069027a01e404b80f71c0e364c31e862507f20fdc177860900ea02ec0638433005235741dd86991a660a1a077c43108561a6c27f40e780d20f84034807503d207bc04b8d731d7501a604b807501ce01a4077811d0382079c170892a81df025c30f80ef01ce0074011865100f205b2077c0fd012e10cc21280ef0c3e18842d940fd81ce025c08280fd0382187c07740fd812e129c034863d07f20fdc07e86090fc2187c1b041058bea03be04b835b1b2e039e04b90fd020a18f41fc83f70c9a182432980e7141a03bc10a811f0c7a10cc2128029003a008c01385b1045e1b341bd822c823f025c10a820f0b26452c03386b300ea109405c822900e209847ce86cd1b6a055c08f8933124a23a442185bb1aca22cc0ec8872823f01d408f81431192230441a85bb1aca228c0ec88608287186483086f50ced047e45c88370c320ce4752867681df025c87e863d01ce28344e740e7812e0fe432683f51fd2155408f80e70d9a08f2073c11f07f2025c32683f50aaa18f487e83f70c12193c0828433086200a400e842b0cda039c0a185e701de02e42ed871906f608da0a1d14b00ea008c16f8d5a81cf047c1fc80970c9a0fd42aa80e6823f0fe404b863d21fa134a082c10501ef03dc04b410587ea0a9404b863d05de0fe41fb834f020a375c6b141059f72041409b807523ba007401180791b460d4c7f44105812e18f417783f907ee18943048433084a0fd40148a090b6617fc114901e812f025c077c0231ab6452a04bc09707ea3f340778345045217fa077c097020a01d48a580710a7a007401380f501de11cc0af920f0ef243fa082c09707ea0fe46a28c6500ea0074013914b00e203d207ec31906460802076c29301cb00dc778409781ca03b4314809700ea0fe41fb8023229643f40338fcd0c12194c331810511a2247c48d83a11ab604dc12b883d22d203f435e86bb11c2242c48c8a0905b6494207ec34700ea192c3ed87e51b5a1bcc34882d3023e16dc45580fd03b221b2082c0ed1f9a43f4014801d14123fa44ae8fb481db025c072810501da0bdc2198425005200742d982371f6a3fa2076c09701ca04148a58067023a1acc0a189311192183c32287e501d61bcc07688450236217c7c281c91212125c48a4143812e0394082914b023a10cc21283f90046050c4628d5b060e0c0c6a98fb512463fa42d585dd0e32055c2dd88b08287025c07281052296019c08e86b30c1e19143f286f30286231c07580ed108621747c2811b0392))))) (q (q (q (ReplayFast.packedGroup 6 0x13143838f3d1a3e05ec1b0c29106af0da48114355826e036c0b78dcc86a73cf468f817b05220d1e6b5815c8683390c14282b505620d02187c2ef02a2110c1f78069061e146c58d8b5908262e2420b8af9017a016c5c0845f0f0e1e143c687810b160d1c22d858d056e39440bd8353217e0da45d28df7097214e488c84f486a71cb438e8e150516274c5b381cf03a212f40f08fff1cf20efc26e8595002600142eb821e868f146c05e8b8105162eac8c9853d09023672190c41316c10c3e1778151175102961b49001050a02949134151861e05441908c7d00d20c5c21d83471e72301a1a3c0590a36110c15f913108be30ac91287850b1a309c3838d1f05220d1685c8c6c86430544034830f18fa10ec28d844308be1e1c70a89631772476c87c415186420c3c034841302a231f4607415188860fbc7cd8cc91f1e05445e843419e42459a19dc49302a50cde1f784430a36117c3c384b90f1a162c3c287810e3a058c88b81810296145c8404321951a0c5218bc51b235a39dc79590f8862b104c66340af80b602ba189c45704c20842187c41708262a34596430d88ae320c6f542fda3462d2a17dc0191e950bce20b8af885df104c9078b89082e10e47568af8853b0adc140421188ae3204697825283cf31f45dc410798fa2c0a01dc03b016a041a0f0c0831ea5076622b826080d301a461f40e386da10b2034c0e303b241bc03441c383860dba034c1e703c2076454d80e304de010452d82071de6423c2af8bc31e420a7403441d981c6078410881e716d60bcc1778b1b189e3dd437e878703b23ab424084231b3a34dc2998f1502da356a0ecc5e103b10bce0f081e70422038c17780410872177c55c8e310c5a11e42a382a31dae088429c917e85df2dac58d8f1318a2093462741d98886117c28c8c528393146486240e3986a072410880cd03ce07640718b1105bf013424081371b3a01ec74e822901e908d609b8e9d1b99082610485b281c708d40e480e303ce076458882df0b2631d4177803516350bbe2218a4f1ff22914285850d0df6314c62587070ef62eec34f8f3d00b2347c170c17b052239fa16fcf11189d092e34f8e7e83df3abc07b41c9986a038c70281d903922c4402d823503ce164c63a80e3088612046ad8d9d04ae05b458d80351a72293c148850d03dd07260f381d903922c347898c36839307645888c4f03ce038c11a843901f238c452d8b1b1dea1bf43c390110391038e61a824b186a08d407181e718a22eec6278d0f01f21c2406fd1c91635007600e80de85bb0074562410f803a043a16dc01d12790b5e00e894085a7007449d4113803a044a168c01d1381090e00e82428207007408142c7803a2dda161c01d130d0b0600e8766857b00748764299803a383a132c01d1a55098e00e8dc683af00740eb4261803a3ca212ac01d0b8908ae00e822a84a7007421b402b803a00aa071c0e3186909362bb807f006a0a3c7ba8dd10df61bf48a48dde81c7038c125c235135e07640f38b1107de092c58d8c51026e120483e850705e62fd2125c44307de00d477a8a4f0e061bec3e2809318a1038e11a81e703b22c4407180f9189d038e61a804114b62c6c77a86fd0f0e313c54d901108722ae46258e3108f2116407142418f0a404211ec36505660a0a11cc7330f821e8207bc01d240a160422d8b77056e42347218ed706d6083429c86090bb6130407b406f80de081211bc01d00b6081c6a79049130d08d61088b6a845b494c137901706f6386a10bc7b11cad085629c85da842717847094211951a079c61f406d803a380c88190c7056a01b2100c7850e0e40f20f7cc6d189507a600e8d4f040e41241588faf128226da0f3c4131875079638f8e7883c70a141db824a83c3076458841db803a01146a78ff3040e27dc05380a3138200ac335846f2025076620b8c3e83ab19048ad41cda382072e29c8e5c83932a6c51f8c4a838f161c82941b7836e31420e1c4350e55070633985191bf6117a0dfd1f702da407a0dbd1a3187d06d60b49076835f161c143416d849235a20a8c059209905260c2845302ca3bfa0a1c9af1f8d04ae3168e4082431ae435e8974823f016422791d082233d843e641019c12033207dc01d049a094c01540f7803a395491186ac81730cfc23b87d0812f188423f8d9c812701fc4d08c8480eb05847648e7680d3017c12a40298df63dd2013c36902d6433c14340238502353476f401d82da009c05c801d049e01a40498075086610941fa83f7156a32c46618cbb0046331c2ee85e3141a3324646913120222f443c380b50dfa2e2477a8b1b14b216ca011c06907ea32c403a900f0f0e1e1437e870722d62f4405e80b5191a2e24146904a803b01a401380b9049e024c219843100520074011842b0a4604dc03c8db701f6141404b835101df0f3c1404097886210ac03480930a46009c09b80b9003a008c03c8db701f614141fa83f91aa62ad412783f701de24544868dd70dd6193c1e788a9206e025a077c431085601a40498523004e04dc05c801d004601e46db80fb0a0a0fd41fc8ab5049e0fdc07780f70932375c13140f780d2024c29180b9096a236c36c80f681df01a4049852307ea2ad41fc83f7039a375c3758843093203ba07dc0690126148c05c86d50d9a1b2427e84b503860de441d81c5106d025e2dd8cc8804f) (q (ReplayFast.packedGroup 6 0x1e1c84a8d07082e2d1c0208aeb15da1bec3838289006a164c52787d92022142c0348cff18ea3a445f88059013e3cf4148817b1d5a38bc21184270c9e413c8398de906650d4e28d834582ce4312179c28d0886343c14987091ade1bf46dc845f0116135488f40df84ca2e240a8826505e62c6c06a826508860fbc5ac8bab0102343c38487070f0a40141a98db9051615dc1d6911e81ab0e741a28c8d16363bd437e87870e021e7437d871b01be2f44144841708864254665835d165a116c55a8ab31dce48ac09e8ee91bfa02ec294864f07ca303c661817b02be12f47dd850d09b6035449a874d12d10d161ce80df068a2f2c1d28ca708723ab420b8b24874b2c6c221828f082e2c948cf835d8fb201a21a2c443068a0d741d1806916360a243ec43a3a33e3c445f7435d868a105c7888b44868b2c6c01a8443149e0bbc2218b1b006a164c1d18c750082293c2858ef50dfa1e1c3818741051204f48cf8a9914fe40445228beb17e61a7c1a282b505220b241658257077a01e45e180210c9e0d748b086ea87472c6c2218ef50dfa1e1c20b8afd202240e459f839b00d10e7606f826502a22d645c482f3a33e0bca1cdc19d0b1a3944010829c86f305d46e6424b8a3e29ca06fc24b01be0de46468b1b0736328c0208aab15520e747a18ca6873b016422185931eea31d437d86fd0e0e1dec3c3809f1e7a0a440bd8c6d0ac210442438f5b212a32aa1cdc03500b205241aa8c0687333bac4d643798496037c221837916363bd41c786fb0732332c661852307290e662218b1b1dea1bec1c7839915ce01043838059013e0a441ce839b073e2bbc7a1439f8b0226521cdcd0518ea148c1cd439d9e2233f21ccc44316363bd437d838f006a293c285839887371a7c17043998b2631d4221870700b2027c14883450b2631d468083991d5a120471784231b3a1b3473685da873334042c98c751d5a120471784231b3a19342ea853320e90e5634f858d05c10e3e144803507031464539437d9d2a478a1bcc24b0a1a2c6c1b6c03506af0a24539424b84ca2e04125826517120d4e7888ba88497054406f805904ca110c2c98b1b14ee29d45c48c750516010409e824b175a14a41a98ba5068a0a4415a873d04ae2f0c3278e2e85c30164383877b013e0b8479e435384ca110c1258bad00b240443c287071e7a395c0bd8f1b16cd092e28c845f0f0e11c41b18e9281bf105c592824b082e0d4c06f80590886404422f851916362d2459f8b451dea177434f84570df63a647a340df81be1e1a1a9c41706a5092e20b8b2506ae105c1a9815f00b2110c146808b0df61bf4383877b0f0e027c79e845f052205ec2858443202214645a48b3f0b1a092a1abc0590886105c1ab8069003a0db4589811f02ce00d45808eff01b640fa1b6c443210d0d5e132809901962be4592844316363dd401a86fb149e1c1c2858f3d02f6391a1a9c26515f10cde7488bd0864312e42868e3b20210c5e2d986830bd50c3e1af8fe485fb28fc75e42ef8a3601a2062c1771b7902560628094842f016410b4265810a00748238a8d054901b6514911b060e10a41028d4d1c8a01b477c417382e63a82100cdb91d463a5c74941e78986094a01dc459235100760a88069003a00ec28d844308be1e1c38e858d1c8a3fec702835f16ce40945ac41718522344a01dc06902e200ea0edc43b04c905c628d84430402117a08cc02100ba48fc117403b8642296c2098119156a00ec5e84119882e104c7028afa820f02cc88d40b58b1a3fea00ec15100d2007408380b516b2020402c851b209a2eac80287870f0a046438384b71a3e3cf4148817b06ae2d9a05ac069064205c404080590a36413405a9131200a1e1c3c281190e0e12dc79e817b03b6351c8ac8c0683b7146c80287850e0e3cf40bd80810f0e046425b8059209a351c20b8b0882e3110c1f78bf11f36079a083c01d02a2041c1b68151003a491c083c069020e10ec07c8bef062e47fc6144107a41e0c5205ac413199100760a8844307de01a452d81db016a041c0b8804d082e2eac7cd8a7715f200745b341718b26110c1f78a5b17560bf453684171f362bcc5b0803f003b081c779801d1c39041e083815103b602d41b6410782a2076c05a8a5b020e105c1a94107861e2e2a05ac06905de0c842c9851b08860fbc20b81710aee468c7cd900505fa1e1c1bc8fb3020e02d42f3881e82e30df46d58593035632445978337016a30440b88e8c86fb331490f8b4086f331f460642ef85de0c8621d8a2885df296c20b8379243e0c820edc15108860fbc03481db05de2eac7cd8df516cd0076157801d20850bbe177815103b60db607c8ba885df05440ed8417171205440ed8a5b05de0d4e53b823715f1076e03481db0b2628a421d84171b5606ac22183ef19922cb47cd8f33181d076e1a98a5b06da076a1bcccc7243a2cb21b6c43d0876331a0edc1db01f211645748481224e09847e741db998e2ad40ed4353a43e296c20b832185de299c0edc1db1a7d0c3e5d782fda34606aa177d1dd05fa06aa0a8c06905de054418783210a360164221836d08be48943c2835317490db6034904d16cd0d4e1b48707098a0d4a190c30f00d20164826851b05de054420b832116ce2eac57c90050f0a31d484b43638a7a1d0a190c41300b2413428d8321171a48948028b870f0a) (ReplayFast.packedGroup 6 0x72e01b85df00b2113c2c0801d02ce3eb477f86fb03061c1c6748d1f08ae0a440e585d4853b03dc00e8c9c83cb05f40f241cd81ee007464e81cd17c507a66b984b0837f14e40df40f79e2203dc15f8581003a483c0f48cbb006e0a7458d8289082a3bc459c8291003a2b5c56d908d0502400401280210036082c60f8f21023e01e4621827702ea04e214ec01d1a9e0a4468f87090dfa3e547fd8c1e83df3e444d684c9098a120c1f240f7803a2f8c22d80f70b020adc2ea8539053905c61838e5881ef1774127859301ee0afc00e8adb17c633d41fa8b1b05123bd438187010e821ca40b890d7054a09040f78d3887eb00747688be283df0a4473981ee82e3021415f8c4302ce14741e1817103a10fae333863f2026153c260846708d61ab4295831b1b2e12aa1f2c5f90616132c06d91be874b359c7f9439581b600aa184c0871ca903de0de80f7003a33c2161d20f03d109061208b3881ef03dc0f44241a3fa32720f4c01d173906f600e8be281ef10f4163858108b60adc0de9035053a03dc80080210a7217e42fa84cb1ca213ec2ed4087865235a43c9401d882e0f941d28099003a021c1f591e9072a0b0c0f483ef168e299c24085770a0e09042a58207167e449c4d9830887cb021c83783ea838705ec14881c2874b0b0c1f582bf064e07a41f28395003a0fbc57e8b470aee468c12083a487d7021c0f482c3072a00742218b25051a1f641d1806887cb021c0f48e0515f90e8e09983a287af056458443cd81b60afc193804d060e0f342b1854b1f110e5616181e9010e03e45a2426d88da1252133c3dd040e0a848478f5504ce0a04136842f1d7d0b0e20b841305850d8657e8ed1168d0b8e099907c858707a4596426584de0b8a0f4c3d7072a021c0f4826506c23ab42148aa915560b0a1cac1e91b3d0bce183817517fd07a6221801d03d20a343ec8069025e021c1ca815f05e612046e683cf1b3a08a417d42f3888600740f4828d0fb201a40af873b02ca04bc209808707ca0bcc83e8a83020630421f2c087007e0c521cac443003a07a414687d900d204bc209808707de022c38186fb0dfa435c3e2878708be4254808850b01260e8c5e88ccb19860e546644337886a0b8218ac413066d07a60f48315010e09bc01f8481026e0bec3c741e983d20c521f1c307079d07a60f48ead08522ba4573808704ca0d84161c05b1bca0b0c6a64315862a07a60f483d7a2b2021a0f4c08701f207a42db8ae7010e104c55a8137007e081c6a78ff3046e41241d88d3317850b8e06382e287ab02f42098bd083d307a41ea436185be04dc1d180cc83d3021c57381e906c22ba408143d583d20d8468143cf890204dc07943cd89923ad486c42099d8a121423e8ee10872154410443c782ea47dc183812f226507a62098cc708262b9c0438cc9156a07a21ddc12f20f90dae01f80db040e00aa00ec36b03760072081c3070092081c2c68e451de6353410283651f5e0b5c73089b50206044c08a417182f605c416543b58a1a13621b5c41706d601a4043826515f204f41d143ad8a4a1a9475b43a3890244e21cec64f0ddd07a601f81e886d709942098b8886c303e404341e78b0a079a07dc0fb155d0bf62c3900083df10e42c081ee84c310e4718424d9b3a25e475a414f8a7212f40a7802a838f031c2ef82a31cba3f94172853907ae0f9c69b85d308ae19a43564151818e04f490c40d59dea2c7c647813d04c1021e20b841301aa021c0a8826514ee2e2457c8361018e04f41ce40878826021c58d40df8a7a3672044c6fb2095021e06a803501be021c2218352810f01a401a80d501120a3c04381c705fa0dac8f6824c86d7035437d87071a3e0a4420b82bf064e299c5a28b3f0872161c4dc8ed70442009400d836b1e063cbc20542fd80b201a401a8149049b105c533818f1611071e01a8069051e021c15f8327075a00d4034828f010e434c8f6841715fa2d1486f8b08810f0afc193826b010e2b940e38cfc810f031c869808702be08d20e3d17106c1022606a8069057e0c9c01a80890dfa1e1c1d18417076a299c8088b3f049a2d1421c81c716921e8417e8b46849b00d404486fb0e0e3cf40bd8d1f052209341c08b4703862d221dac03501120afc19380c7027a09ac8b390d315ca423c1b043a3806a022406a8069057e0c9c1d190d3075b105c1d2cafd07c62cfa1d1c2bf064e02f402080c7027a2a04094839da2ce423a1b0c2bf064e465a06fc0350886037c0b38f69082e1bec5968707017a2f4402c8f011dfe45ac68f8c0f02f6330c262836081bf00d4221806907ba037c5e88059073a303c0b281491dfe330c0bd85251c920a921cecab5031d037e05e83a281ab104c13280df01aa2e021cccfb32191035606f80d519520e6458d424180fe3c7c12043998732037c1268f11194d0e6606f8c8c84c300d45528aa9010e47b40af8c01007a036c2c3839881bf037c58d8ef50df61c1c1ce8d0f04c21bf43c3828908860e945e887d9202201a47748cc2874b09841d1c41716590e7606a8cc904c3037c58d80d5073a0a242218ef50df61c1c68786fd0f0e105c130824d0fb20e8c034426188862bf45328a67049a1f648088b4500d22cfc21c858708b23b3c1308f41080e100c00b801b1d6a45042b8853a873b037c58d80d5082e2d1c1ce8f131a050e762218ef50dfa))) (q (q (ReplayFast.packedGroup 6 0x48424d806f007e01ce1c18fdc80df03a40a5859315ce01c4090849b0b4a0b54254806f0cfa089a037c59301d22b9c03885a502420b547bb81bf0952052c24d803f00de075408980731ad204642e941d58fda03320dfc1210b262b9c038814b093a09bc0df8383046106fe0a5826f007e177c090859301d22b9c03882d51eee0e0c11785390ba612a415341218b262b9c03881210b02052c0df822322c104860a5849b007e04847ee41bf82960484817849a8243164c5738071029616042a4854f0b4a16a418981bf0b262b9c038847f0a5616942d4812103aa483c0f942bb81ba404a0dfc59301d22b9c03885a5029612740df867d0aa212a4113816d074a174c1d89182844f0c0480941f3819a259a0dfd103029504862c0845b058e0c247b340718b0201c422b81f30b0204842d983ab0243127409080710296089c1d481bf00b63ba415d835107d106fe0a5807108ae048424e82270b5a0ea421e858105a6033492181bf22850b4e113849d029601c42d683a9087a0fdc1e342278296127409080710a9e12944a2863f0d4e1a94809830103aa11bc180803f044e0d241698e6107d23a2416081f508d211b425743a98bbe16b2138c19d1d01048603884570b0204840f9c5dd0d3e3d9c2d6412182963b442c083a90b660ebc0a5849d07d609a413880e90b020ea40f985df00e20fdc0668ce10816048431f86a71e423984784440b829612741d4803f09150fde2138457027a14946f682c31b6e124c88443eb82960ea4817849c878f00fc9218e3f1abe03321d7c5ad07530ea42d383ab829601c422b80e90b02094c56184848753052c03884570b0232047b386a5224e404a1bbc06918790b5619483af075610aa12ac50d19ad01c60a580710bba16b47ce858112ee320404384a50d32404c12a830105a90456248811480df3c84096806e860300fc138822507ee442216ac14b04aa00fc03885dd0b0225dc64085ad1f3a129434c9013010e386411383011cc200ac07083330562353a12ac0710bba16040a58adf01d20b52038c14b01d201c477b8ce106ee095213dcc93178a10c4618425580e212740a58d3f018211fc2c081f3087a3de420583a904f60fac12a43a9807e11f2038c14b1da201c424e814b078e0e940a5803f075244fc7ee43a981d2052c01f8ce1075204821e3c49d03aa01c406683c702950ea6245814a80e3052c1d28070822700fc18e8269026e3a22038c0e903aa01c40a5854f0aa212740898ff319c21224138812107520fa401f84a91cc23652244c489024112861ba8e18822700fc8158d971f16050476e407188860754066814b093a128401f84a7044a01c426981f5153e12d48108113153d134e11484aa899711b424b44ab82ea0e42253c4a7044e407a254cfcd1559129e01f822f0042357a252c5810846169c7b344a18a9e00fc6b9902b1b2e050471e8078893f1464667449d8296126e07c82a48817400c29542d5999e2cd420c8cb0854f052c15382d50815125e0898494891735cc7ee447f88fe3134287851d1881122689f846e852f0a5c523448589823d7a1a8c35121790dde1bb8ff289072cac7148b8688ff31348d28c4888fb35cc8158e1888f3143c28c8c9a88ef25bc4b986b512e111c65258a490d7228b2237c03f1c3102b64f58351015911ae4ac896f0d7a25ca233c97112de1b0c4ac412192be04842c1895a88873b440a54335890603ca13dca331462293435c8a2e815b0cd413d8d15015907360e68b9a886f1a7c29386ee8867292c52386bd14590756837814b82960752212c05102910e7e1f390da838f006c202414b8296071c20c80e91e2232c20e3c0e91669060602881048297075458d81c7133e109407481c708ce052c2198ef50e021ca405e806902ce0adc0748d13073e05ec14e8ce08297119c0348425088610dc07485b702ce146c77a87010e521bec3c0871b19ae305422284bf0302052c87a9080886f10dc0e344679dca071a221c1c70b020adc800443781d210ce05e8c94872b1c9c392871d0e0e3ef21a0c00d1dfd092e01e8394838f071c0eac0e9199d071e90781d5038e03a40668bd9163601a464a8581068200e45c982890866092c1488ce1050217749028539239d0d0664a8cb10b262b9c21c9205068229c41c78aca8683100c130858123320d02151caa7150d07562c98ae70bbe0a8c7f281d51dae14e41068d370ba6115c4bb8ec30cd2359c33f855b08063cba219c0351dea092c37d8ce10e0e3a9c0bd817d0306305480e8cd6886311247d58c02843f00d4796821f08e6392a0e3cecd038d10be0b28fef1f2910b6181827687eb03c470f825705f5071e0748ccf01d2071c5c98b1b01d22f6464a8449071e3bd467086fb0bba14a409e878107ea0f843418cd70dda143425c868909ea05ec78d8fca885735a42e9442581d22e4a208cf9f1825103e222844917ad102e137803f02323c8472d4403808211e455c43fd827a3e8a1fcd0ff17090cee0cc833a87ef3984070802a87eb17743418a428487090c13b43e58d7a276a0f2c44f00b2079210bc2170fee0014763418d830606321e1c2f3004a47da161c19f0fa50a761e1851d03a107362878ba281d33c4407441cb805e052207bd1ed1ed22fd2074c2a505860a7407b8557039a016400e8adb197600dc0e58c4301d209ac60f814919d1) (ReplayFast.packedGroup 6 0x28c6a08ba48147015c6a0809500de028c20c90d7167d028e6628c0d0f4205943c386fd02ea120c05d8942812b02ac051809500ae35045c28d410d661a2c0378587047a1abc5c789730176105457b40ab812a02ac051805721a21a2c359806f0a1e161c7d2823d0d5e292c50f82890172276c0b28bfb151601244b940b983d625ca055c0b9193a028e359806f058e035405180950d16015c20c80ab0d16144c2288d41149600744b98af503be294401b90c502ca0f5c58b40d58d6601bc16380a3012a015c289868b1496114400e8973016e077c0f589db170629440b28c5d02b23022051c0d500ae1acc03780b9029a028c00e8b20829b02e406a80950d16015c055868b1a822bc41748b0102ca05d44ed40d5883202e400e8c86814702ec05140ab817625ca051c6af20b2066c0554095812a0b42024c0491a9e081c4d990c701460aec0154095812a1114289805700de350406a8a5117550356037805701aa007420c8c710132435c1b040d5803a32d205ccfa700ad025602b806f1f4e32a202bc057017202549078b9a812b015c05c86b3036631cc0378ced012a326c5f08293159a32e4568828921123f1c12e87030df60ba43a087070e36307450282cb1a5a43840b29059078200343aa8a1f029a1d848f740b9a41e07c405c80d50d16015c359806f030e2d5414482c7143d061e0f8818901aa02e402b86b3030e07340fa82e916c907d60c28fa90f4e1c3c79d4187852611443458ad505123bd484480e50e061bec12e82590e821e9438382cb0b86170479d83c10c7214c42b381871d8107c60c4805703e206cc5e041f183662dcc174842f17f5062605c80d500ae2e145e781b30526317c77a86fb0e0e3bb41748c0a81ab025402b8b7f178e3224174842f180902e61688057a41e06cc04a806f01aa015c05c8447031207c45e48b570a3229420f8cca3071e2e920c4c44716ea00dc28c90c502ca0ba45fe40b9994a31fc5d3838f17d9015e2898445012a035405c8057031229445ac41898072144c5a78445218a05941748bb280af02e406a8039012a06cc116868b088a144c0c48293003a117c3c3878b0f0a38543ba87a50e0e1e042e18e671e7634b4298841f00ae13c42b387bd0f2e00743e783b5216a0ffa0c4c0b901aa00e404a86b3036608b4345851300de0624222851308be1e143c08fa905d22d7a0c4c445037643140af9071149625cc0ef81f5019607c44f98a3900ce26140c48187067e35e205cc1b301aa111428980b9169a00dc862816505d22ec205cc0950d6606cc06a822d0d16111428981bb00de0a54162829308be1e2c3c287a50e0e3cec6968eed0002015c05c82e916b902e60c38513058a170c31c868b088a1acc56a90c502be04bc83881bb149625cc4c281f5017228e2162c01d18ad0a56065896712e61abc358912d20b23f4c1c9923112ae25644aa8949129a0b14175833d078a0a540c38a9d0bed08b6222851300de08b416d8bcd14a22d6a16dc06f175600e42898357003a3262116c01d18e103560d9809500de1464806845f0f0e1bf406a8c8b170e3bd463040d58a3201bc04a86b30b2606cc116900d08be1e1c37e868b05b6019c3c287070f020b9c0ba9071149625cc0ef80d513e627745a8818516c10ba62c390b685cf31545de8f3b1f5205ec4ee8bf685b701bc06582c712e508b66488b8d17a60e3c6334095812a08b2032c0651be50b460378cf2858f1ac482c8220845b1acc037822d1b1a0f7416882cf036611ac06381df03d60b1c17382db170a2ac40b2818f18150b9e037822d1b1a0f7416882cf08d607ac0d980c703be0b1c85382e7083235da173c2cf0a16403422f87870dfa0b9c58d803105d10b9e1738b1485d32e248f68c0e85cf2bcc581803523d90b6e8538b1b17c633a45ce8c1f167200e421242d187ba08b46b98d631b1e0d6c17382d1045a0f746b1835b1ae605d41c381fb06d23622168c4a303d603ca116c22d12ee439c16842d5812e2512169c0cb04f209044a6422d845a10e4855422d80de08b416a8467225a11da116c1b305a601bc16a85ad0bfe1aa451b81f5142a0a5c23c822d003a28ec0e642d583660b4c03785ad0c42156c6cb85370a6a0c7418d910c85a701bc1ee85ad0bfe1aa451b8d7309550b3e21982cf0d8e1afc52b42cf886628e435d8a34836706cc0378ff31a9e0ec46999102836706cc7f990151a9e0a7c2c38207009201c44f3813321210b1e4eb83e5138d0b164a68959058a2552160c01d19c109b61748d3284631abc354831b0bea365a0d9c06f046209b40d98d4e854f0364179427189423fca118d0e9046216b4037826d045209a41c48ef91a9d09b61188237827a1fb2118c5ad0aa20a92111c52322410456247822281c303840928114845b14642878ccc83cb058c0f24227857a08da111c45904e1006600c84ca8413130c1d641f3a1ba0822095c64302550756061822c82433b6409041b3859e06ca0dfcfdf137106e60378c6c8297111c7cd4121a06a1cfa08cc05f05b5044e0408616821f103c666845317a901c608781b880df164c57380710d0601ba074c4ad203209b407a407381ba11ec16080f480df164c57380710296048403783851ded01be0a580f9088604842c98ae700e2052c037849d007e01cc2c085490a9e16942d4831280df052c2c98ae700e2)) (q (ReplayFast.packedGroup 6 0x1cec10b8211041a0a047d783db0606364c0f98390842f0c2c19a41f389f60e743434187803a2b240f98186840b00d43fe41eb858233d20cbc197058207aa0cbc197003107e634183e102ea0e320f5c019032e33d20efc28901d906f60ba83fc832f05d4294806f07c21a0c37686b1071906067a6808a82ef039c64e40e582ee0ff2001c1670a2a11143ec90c50642165c001401981ca0064073415b851e056a090c175025e14a42408dcd047a12b2088c13322a9039e00e8c9481cb006464e40ad8e821e9438381ea81430c1c02d803f040e3bcc01582052249009e28a802680db0a2c1468b7880bf06f45ea40278222401200cc027003203f2013ccf10033017c0138019008b0074658402780da017c11680a107da009c02280b3103e0e64746895102be165c190404580da009c0508045003214b40d581771c4a10a4022820718fa39141b2807102ee26cc1038e250852108c0999135060e3bec05680f303f60e442948fd480db017c1168027014206ac0728a5b00d200740738a7b00d9039e80887850e0e12e41f6894f030615d473d8ea681cb03042868967003a14a467040a1803215647da8b1b0516285a016c4b5005a12ca044c3ed039a3a1a02fc05f00320a9202fc0191976017c66740878e12028203eca292206040c2148efa80bf08b40d580270032017c03e8be3089612e41f6808100b200cc53480870a22060c0738f07090e1c2438584210f4615d427a85d903ca31f47798d4d0362308c54581531f5d021e6238a95020501f65f185591f6a2c6c6218c7d0516060c0d889e480bf411c013402d88ca125a013c019045a009c016805f00ca111400e8089164d00b60138019045a017c0168065803a2e0a016c445051a007428690110fb22944527878700d2317401686fd025e0c1c8bb808b02ca302202fc027045a019407d4027804e2e72019c1cd1a1d009e03e8027249a077a013c07d045a0a347e383ed035601fc37d8705010e15d437f87770066017c090828d1f8e06ac37d870717c603948be8f3d052205ec0138c1e824331a45ea8f3f22fa104202fccf50aea14a41f08e451de6454c17883651cc2017a087c4b91bbe3b9465f410b80fe1c1c8be907b1a3e3cf4605857504b1021e25c907b021e1e0a03ec019197501962228037010d017e1468fc70df62f8c8be836b183d00ce00c822d0066017a030c45300f9017e65d8b9d03560a3402f4033803208b40998cf519762e7459c85290356318c019828d1ff22f8c37d917d00ca307c0bd816903f10066030801901fb007466e407d805e0602030ca8d00c1000e00180090731018600c80fb00320a34030822d088a0d72030c22d0032018403e80fb803a2e4a03ec01d051a11148cf850d14a2117c52787870f0a000437e87070116057c1f18bbf1cae120484c8bf880c30064116807d01f62eb400e80d1103e01a457a900f0f0a1c1c83f825d16a601845cb40fb845a006403e80d1051a207c41080fd01f611142868a510fb22c2a07ec28d088a03ec286845f0f0e1bf40458aff1f6615d47fd407d803201f407e801d1731040613c894c81fb0e8c03e8019045a111407d8b1d1686294207dc445011300bc043c50d149d01f62948133090212b411e807382ea373a00cccf100320e8c00c80c500e6006411682790482220c0dd8cf515ae2b6c59c8b1b199e2e741f0813100a627ec37d86ff1a720b4c37c83970132086c19f83c90ede1dac3ef87390c9627fc25c907b0c9e377c2ba8cf305361a8411d8197024101de2fc860480e7006403e8481003208b41d19099008204f48cf823100ba14a4256823d02ea03c202ecba319aa2fa410b8c2480332a341168019173a0a34667805f07de017202fcc4316722f8c83f8d1d2095017614680d119ea018403f8cf3188615dc78f808880331204020822d1b3a10142118429003203340398087190203a42ea805d04c601dc694826923290176066801f00be017459981371e1a0f2c07a40e99ad205b41e840738a7a40b43d58821103e25b416f823109721df46238cd301fa2f9a00cc041080a10a42138d9d045a153402d80fb0aa6152c6ad81371bca09a41158229044a01cc00c80d901d212c4295863d0db61b3c3048371066503ee02d8041080a10a42118101056e344c2ea8539021603ea080c05b0082101421182611b4a356c09b83cf01e20d2c13b8329048a382c08042619b3a08c402d8041080a109c29e815f1ab6095c1308ba1188e31e410e803500263e441888c2284c33bf43e391af173909762bb88211e3d0966148817b004d08fe0178eb080c316346e082b70d4200840308d1321de37da10bc165042d08f6012801884630a2c1468b72845b33a40fac01d19ad07c63c5878509da1d043d2876283d70a342bb829308aa1efc2de8d2d0fd6343c79d90450b7e08fc8048055074e3b020efc28d12a107363878112836700dc14691151ff1066e09782f281ff03fc7c6418989a20d320c3cc71172e294464c415988063cbc13040958d66028c04a868905aa0a5a051c6b301450256359809508e1053622a8f2681ab00dc75840b992e641644aa40a3949644b46c680958462295202bc41b1c65012602b90d1012a015c0518c1d1a822e6c0b28fa719360124639828902ea269a024cd411736059402480ab82ea250a024cad3159e0122051c09500ae) (ReplayFast.packedGroup 6 0x2f3a036cb9d00ba149409e803300ce17b42ac83e100f10176019805d0bda2e7465d852907c201b41468cf080db3f1c3818741007e081c2c68ffb1c06391414882b5059201c412b8d9306f6386202ec13d012633045d18cf919de31ec036805d02d202aa049cb9d0ab214a409e806707c201e46568c5f179e32e477a810b0df501e6678823100933ed41a684730b4619bc0248981145625946b289c903a627b2024cfb50312168a019c03301ce3274019c0931e26024c037803300923b3403c803f1dd2066a03cc139003a00cc04980491dd201bc03c8b53177e2f7428c80fe80f304e40198093009201bc01e812f1eca03ec00e819f00f2317401b8449003a14641c790c502ca2fe20cfc38f18e104e6049813900660124774809300de00fc019819b8d66353c7f982070a4a09b479a822f04e235cc167413982723b340494139812600cc0248ee900de2e7402fc05f1976333c58d81df19e5046e01a828f1eea37c47d040e5803a2dc2049c03301261acc09e8041090205d407880f3047608f40f44093a08e024c07280e6821f3ebc70140e58126039407e40ff888e2942072c0e5008a024a072c0e501f6024a072c093006600dc5224093993a411c04940ab9f8e1bfc3bb87030e6200f479f847307e9024e04980ab06862f92055c093015610fc146803300fe04f40ba821701ca03fc0d58ee9181632b465c867302ca043c71040ff8d662f3c5db80370ce6059469a8dc513b2143c2bb868717c207645f340e59eca3a0c84c83bb179e2f84239819b178102ae2468b54812702ac5cf8add15ce024c04c813d0676449c0ba82171c6e0394144825918ee0d9472240e581562e7c65e8cd1012603b41088cf68157024c21f80ab171e07cc0cf8ba08157024c019828d02ea3d9433980ab181605944d340ab851a3d9401b8fc7036637c438186fb0e821c1c055817b04523cf460940ab8a7a05d419d8525027a44ec0fd83bd07a60b3412b83051f69024e049813d00661acc0558b9f197a33ac66880370a1e01644b38149184205d410b909901b63e4407284a306ce395423b40ab812604f401986b30376019c33980ab02be085c49b897102361a1c388865d0cc61d744b991ef12ad03962648686812700cc049813d02ea085c21f80990d6606ec03380e50cde1a1c32981d70cba198c22e85b701fe06d44d98231027203cc23981dd02ca0fe20eecc1d18162fec0cdc5410f8504e63598383141503fe4be89db137e046c1d087110eba36b46d786970fee3882072c175027a06ec03380e5041e066c183823d01fe06d43398983144a046c19c87130e8e0be207fc97d13b226f44e6861901fd03962ac80e5036a19cc09c8a52836b45b45cf41399f6a307c0b28b8481cb27643398cf0812705d409e8217007a1acc26480db22ee1a1c1b381390d5a024c6cb8a36812707741ba81b48067024c16080328127024c060c0c101c907e618a8bd8832f007466f409380660b04019801d192a065c049859315ce07e421c8041080e151c55c8527027a2a6475a869b0cf21b9c376864f09320f64730850303ba48620fcc03303f203ea03cc2931dea34e437d82570e0e01e40278d2c83f3065c7b28033003a024c0378ee9044a2f6400e8cb101df007460a8f9502ca1bec383871b1a5a0034759835f03f1024e04980e70065024e0cb809301de05d411d424987b60f4c199423b8a4a38bc6b983ce81df149c077422982ca36a4002834081df04bc0ba83e103f61cec1d184811c5e37342568c750c9e009407782fa8127024c019801d19ca10fc0198093032e00747b28ee91732306c5ef8cb7089248342bb81f319cd024e0198093003a3f9c6594093812600cc00e90ff1705024e0cb812f0a4e05d41f081fb02f600cc00e8f651dd208ec5ec828d08921c343e2801d0126059460a4093851a007442c89d101161bec049822582ae32d210dc01d182900ce8238c9d173a086c0198197044a0594114422582be149c34183e1246e1cdc376869b02b23ba47b2806f04920a2453e822484930594128422582ca2fea10dccf502ea04bc0cb852709c606ec0338224833f0fbc7748b551eca067c5b24029851a39bc34f8527089e037c0b28a890b1a040c170802917f5037e34f8527089e0604045817b0df60cdc3ea40338436065c77480df195633e467d8cd517d20fbc01984bd04533d9461240df82ea037a0cfc4bd006506661f7803281bf086c0cb85251dd23d941f08d9302f6037c64f8ca119262f1c602857707de11340cc8f3c81bf065c29283e11b2605ec7b2821b1dd2037c5cf8b55171e2e845b2844f1e760fbc2bb819983c21c2206fc1970a4a0f846c9819f033205ec8a98f65027a3ba427181bb00ce0964114824901be2f946688c2102ca060206fc067044a05945db848101be1efa112c9d1044a25f2124cc2302ca092212cc28d051234f463b9109046d08a61288165045109466118c13176e03b46054229837608a2124ccd303022f9a122c44f05c1088e21a82230b1108ee2c68525061a115c34f91e307c217441288d93086e15bc0cc864f0c0e3eba114c9a312f6089633085208437065c19d803d0a4a0c3422b813d0b1a086c75684811c5e109c8ef82c3044a0ccc7d78bc304921752112c03d069e0d647a2421b832e084621f81f388ae0a640ec858d06761494186813d02ea)))) (q (q (ReplayFast.packedGroup 6 0x27c5ec843b02a247fc28d9005088e1fbc10d4151887631f428d9005088e1fbc3c3801d000601042188a85024608040f8412388620a2c5fc409f888e0074031809f178a421c5a9409f8376018c223801d013e03ec3ec828d015609ea04fc51b200a1e1c37e8447003a027c3ec8f75228a315a04fc01d16fa29bc5b8828b047207c2031c19700c63c940014063888e146c00e845f0f0e1e1437e871d013e2f6c5a98a7914f63dd40b38063177e0f345da409f888e146c22f87850e0e00740018aa701f60d4c0008035013e0a448ac90c317f1042e0a880328107412c37e87870a36117c20d841d01050406200862d05b902ee35980188107000c020904b02ce048a001c0030215018e223857701060bb405d817f1cc5000e7fb801d19623fdc0018101034a04c437d870700c600745ec8fb102f647941498cdf051a00bc539850b157e2b0c37e87870dfe1be4381874103660afc065849f20220bbc6708cd7033e3d6c34f87d51636123c92084c3009906960d980fa80c704047fb8003036600745c981310dfa1e1c3818741005e0a3455f8ac3148a40446708cd70a4611640d290830d3e305425e8165036a08240ce8eb7248210d4260804d23fa0b2414885db2282005c0318d69080d06d60808ff7000604c4380879d0e061f14017828d003a0ddc1a99093083a11cc0258fc8834b3fdc001801d020206cc5c981310dfa1e1c8088cd708b200bc5228ce10a461c0c3e28abf15860afc2c985e719be06d47e19005052219bc17783e10dda067437886a30c9e06920d9ca8d036506f663e8c14836b47840da419f84be41041de819e836b0a348a681310e061f147e186150f4a1d0400e90a10592096c3af9006833f00c422480511bb6270c5394101803a2cd407e920f0201048605b8f62820306cc07c81011fee000c00e8b9300de1eac58d801d04aa2942080c06f003a337c7fb8003003a0404149819f1725040600e8bd91fee000c15f827923fa06cc03781b501a20bbc0808121129506d622c806f15ce3fdc00182bf033a149489d811a83673fdc02241a19a7603140674101857e47f4080419fa3c22c6a024cfdb02fa01220cdc58702d106262f38018811f010c047416983de0da462d415b817e099a0a4c51502b504e6539851f196d04be6e9909d1c3101360268e71080d000e00180e68243148c2f5411b8872161c8d38f6f1e820c5a087c04d1a9e154410389a90465000e001810b803a2cd207fc6fd0e3a444c7b4402d82d60f741b480c1070e18ac34385910059027603f8447238e00248624003808a027400140c182d6383204ec09d1b56105c060809c81bf0f7405f819103ee091c09290e5003e0d9a060cb93010a015c0c9806907ba02fc2c985b705420b942f28529022102760608447005e0d4c02b801d17b201a404e83a316350276034801d005e01fc2bb8447051e266c55e8ac1047229cc7ac8dd10df60f7426686150a7e19c43ac83f10dee224202bcf1101f9000e0cb809d000636ac07d4003813a03fc03480df000601a4177802f02ce015c00e810b1ed61c043ce82ad0aae33845618c1519ae17841b7869f21d6088c337864d0dd1042e670908319ad03fe6f1819681df02fc1508e1681c305ac0fe409d808a01b40cb809d01bf0074077409da0de030406f801d00a2112407f8b1b1eea1bec3838dbb013a0a440bd80e12136484207fc01d005e2c6c670828f0701030606080fa81c317841be40578a3219cc02b81c881bf030407f80df01c2042c00e8f1119c5042e28d8449021600bc1a2410b80de2ea207fc197018203fc0288449021600bc087906f02362c6c6298f75051e426c37d8bf50e0e05241148dbb0386312a08dc5190ce6046c58d410f805e11241a9410b96d6472c84d8b6681ff2fc4060810b16b241bc9258bbb24021bf43c381c121e203fa085cbf121362ee2060ce8b018201b48e5806881ff2fac1098bf281c3038462840ef80de3372070c06f189d037e5f8806f17dd03064fa821a817715dc25e8447200a471c3c3878507e60fc470a8e6909ba355c33a86710be102b625c8ed481573fec21a8f9081270da406d816f20ee04d40d0407da2c613140524079840e34f403e407180723c62019c029006601c4019802900be01e409e852915320104127858d1a9a3bcc4d982070b920ac415a810f1cc2093416b80e11ce101e6019802900be01bc09084570d3e149c09784811c5e0de463a82fb1b3a193c73687190bb501c678985e6805300a40738029193900b67cc8372805300cc01480c100bd00a6014803300be02ec0de4029805200b4022406d803a2f62024cd1d1e7500b601680fb005100b6019802d009229f402f4049805a00a4019805f00de01b41448fc4805b00a40ba812f007a00cc1278049054e0bcc183805f004a0f8429481fb05f62a64917910907660e2c36c802c809304bc019806700be156435983e10a52007407e9145009101b67e386fd0f0e40440fa8f65007a07e407791908053411c01980290d66017e2f6806f0bd5017638180ad0df500a602e80bb005201bc01981bd0bd501765ce8029006601bc02f8a7d0bd500a601985e71dca00cc02e85ed1cde00a46058cbd195a2e145e78165051a037a014c029173a33c401b8ff90e061d041468e0305220b2412b8236805301740368cc1197a32b45588b850052) (q (ReplayFast.packedGroup 6 0xa4c4d7865884db0da47c8816f086a3d24142801b01b63e4486184c902de0da421a84c7053e055483b828506623d4203ac09f00ea054212dc1e10e123d720fec0ab22dd075612d81fc809b190c026407983aa01e2134c03523e5037e8e680de81430af4050415b8bf6056a105c20b1ddd04562608114821f16dc087826780da07bc88e87be84cb00d44e2826481731a2c05c4265a3e632aa130c165029104a601e812884bb06340e2425b83de167c0e042598346167c0f8424182fa046a001c0030481095600190e084a3000c52e423d800633da11dc00319e508e60018ad8846f000c531423380062a2a118c00315b908be0018ba0844b000c5cf421b80062aea109c003188d08460018ae08413000c55b420780062a3a100c003152507f60018af683f7000c5b441f980062d920fbc00315c507d60018ad283e7000c29041f1800633c20f7c003167507a60018c7683bf000c66841dd800633aa0ecc00319f1075e0018c4483a7000c64f41c9800632220e2c0031881070e0018b368383000c59441bd800632f20dac003195906ce0018cb8834b000c66041a3800632ea0cfc0031871065e0018cbe8317000c676418780062cf20bfc00319f505660018c9a82a7000c61941518006307a0a5c003189105260018c0a828f000c610413d80062fea09dc003151104e60018c1c825f000c612412380062c1a08dc003182503f60018c0481f7000c59c40eb8006310a073c00315b503960018cd281c7000c59840c1800631a204fc003199d02760018b8e812f000c649409380063352041c003161d01b60018b2280d3000c53040658006317a02bc00318b101160018c7a807f000c58c4039800630b2015c0031545008e0018b84803b000c5ce400997c6000e011806f032e00ac02280370012000c15f8033088e0d4c03440098006002405e80e6801300745e5801d000600241ea8bd88057008c00180fb133e00740364029850a3ae4015401d803a112402290a5007d00760348009000600a4747801c804f124c0d18152803b024c01f802701060074224800900ae00e48528c5c80af00742248009214a321a01fc023241e020c00e80230b262b9c538819b013900e61b68ef505121c0c37d87410e0e00fa013c083004e015c032844900720d4a02bc02701061124852800300463c8c07240278106112402b80270f11015e00180231e46015a041c08300d1024e00e802300de337a041c003027a002401480c7003a008c2c98ae72066459c139908b1586272c7304023803a337400e8045000647745ec808300460afc1468449000600cc1ae403f85263cec0e282ca8047039c0498557000609bc01f8083003a1124004915f1c3204bc317858f00463914148835f012e01a40a38ffb1829025e001915f007e09bc70c862f001204bc2c78023053e081c77785fd018e3bcc09d4093801236840418097012601a400e80c1006e3f1404f8cd6818300740048c5d029232ba04fc28f013d025e0498069012e007406080371f8a4644147821322f629ca060c01d0012317465a8035051e084c09c4097803a002465891b51f89024e00e80090b3e32c2041c00300ca00cc02281ab00d2104c87f8bd9154e06f2032c0fb0006018e061910e808b0024022405780ca0026004806f003a33740018057012600cc041806880af000c00480fb1f1e00745ec8057012e018c041c0830181018e04b801d0892000c049803314b603ec28d845f0f0e3ff43e584730a7a31f407182a300c5038e04b8aa70a3600740498c7d1b7a048c0af859c818300740498c94812f000c049803300d1024e004806f01fa000c05e806d0012426c83780930892007404b806916363054147817d0451025e00e8009012e000c0238041158604a204fc51514e50276553801d16c5025e1b28fe48127000c79280fa8017025c3284009803a000c049800b133e000c049800900162b2421c90a3013a11043b981e702b102760018093001602f4004803305de061a049c01d0012000c00580bd006601a464c8ce3010648845cb4083851a020a004c01d088e000c00580bd00660bbc03490a3013e0d4c22f8005006a1e1c38e800901f2281c550809301822fe478b8c6a8013111c00180bd006601a41a9803500121f6404e8ac7014231ba04ec003006601a40b382ef013a0a340a584b71f22300a060c4590235027e001800b24422e4a031c9b31355002e0058f13000501560ac8edb0cfa038a013c03506a5002e0cb80fd004e01a40018033018e34ec00e8003004e01a4019804700162d4c02a850d04d62f5a02ac01d000640143c386fd1eea3a3c5df400b804e002c03480030066142c06383dd22ad002e0138069000600cc06390050f0e1e2c3c287a50e0e0304031800304de1c1c0408577088e099485782910bca397c7df8ea70d66004402a800b074e0e640c584bb0ff5018e6dc86fd0aee007404f8062818340143c287070f0e1bf400e84bd222e002c0048821102e395c8f685e50a4e2e4204fc00300660f7404f802d02d60da46e5866f20520e1c2cd82910a7a3a9c7ec817b01d63a1204fc3dd0181018e5b18f7517f1009e031801d004e32645ee8ce308922a9c60c8c7d210e2e5a013c01d00c6146c223809f192e2f6c80280270fde1e1c3c28cd9182e1bf43838f3b1a5a05ec0008f691eda2e5204fc01d00c6) (ReplayFast.packedGroup 6 0x405a845520ba1c2c3d1803f01060a5429480b50002115482e870b0f4600fc04183df0222063c86182d922a5020e030814b03ee063a01fc4b9213d00060e180d90106060c04c803f00da09b409181610fee1bec7b480ff00021c2478340d9807e01b48db823701c60704039c481026601cc0ba8217004a037406c80f31c6e423c181810a81c700fc03691b7046e070c04283fb006e07542c38169220e048a01fc0b5007e1bec3838d0f01c500fe15f80991dea00fc08781c103fa3e4a034c2bf04a201a40f7826700ba3dd401f40ad9ed202b437d410b84160cca083c9af01d902b63c0870708aa144425c8183015a16e47a74105800a08f41498d1f19b902e600285e90032074c0ee8293017103a600281f104b208ec520817681a7161c21c8ed7037e071a05ac0050475026e8ea8d0e811f00cc0c3407b847a468c0ef406383f608940c9822e800b01bc00281f0808b00cc0638175046900160218005008a14940258481224e04cc0ba80731f2e13ac0798217004a036418185891f6d011e019804704d50116082800500860e8c039802500c601141164063851a0a3c72e8056808b01140c2845304520412022c043000a01cc00f810b01ba0094240813302ea085c1d1804b09d604140228139046604f409184530b120a3c32c8291050101160028e7500850016075806f016a077c05a807b008a023c0318005051a480c82586fb0e0e1c6c0f5858d0d3e115c071811b02fa409404d835f052208546fb4005816a001404b40b5820e01ee075806f03e201ec03184c5008a0014047845702ee480c146904b0df61c1c0f5869f0e5605ec071809b052216342ed85391bb901ee075806f03e2023c0b38063098a058c0478167089e018c2628045000a01b47b581551a9101160478085000a0264066806f00c6010c05a80e906ee025c0ef811b008a0a340be85231b52034c09b82df1c5e0464765807a81d302d402180630082023c042800501320334037811f03ae054c5fa828d02ca022c37d858d0e0e347c14884811b3a03a40dc411f816a041e002808f00de018c08f814701fa480c146812f2096148c34f820c816b027c0758059089e023c03184c500de059c05a810702e607a401a820502aa3bfa0b9c08f02ce041c03184c502c70a34825818102ab1bec0bd87071a3e0a440aa4107816a023c0b38059089e018c262800500de010c0e98057006a3dd41478eff0e0205ec3ce872b020e32aa047c0eb000a023c021801d012702640d0408f813e023c02c844f0126010c0208005013203340fc8f0f01a6120409b82df013b03d403d83030485024e00e806303b6010a002c0eb21360274037816300c6027484d817902e6090402182bf064e046c07f8709000a148c34f85e107be0c34376868104460dbc148809b01c50016002809282f3018c04e909b008602640bc811b1d5a109c214800501260aac0d84005897a059c28e8673225238cc3cc80050e3645ca0bcc09d213605ce08f8150820f147433984e106c6168204ec09d011e07ea04ec08f213602740fc830f03c9018e075822d020a01bc0218063020e060c229806f00c207bc0918229051a081c036410782ce036c0c1848100c214440f7816f21b2373401f8117051e0802031c105010a041c0b9827300c505ce0378163828e047c0ef40638086019c0c183fb0a221e7c0b186fb0e4a1e6407b81cf03a2415c000833f0cea018a0b1c70722fa0a5a083c3550085041600e808f951a010a031c46109e5010e0d1809f00de010c047825900c5023e0478457008601bc04280cf098a10fc14c408f8086113c04740cf806e03ac7808150811f00dc02c822d020a03aa038c7a903e501161bb92030125010e021804500c700cc1524045808605cc00e4043834601bc0478063003a07c4021804500ce041a022c1f100e2010e2ac8c7d01d605e47da804302ee011408d80c102c60a6a022cfb502a205f414e81630b6e01140f2869f0bb22752038c099041e033c13d404580b2113c0be8e771e1e0a7438480450e5a1dd42a0828b00e106c6755899d0e55018e0318415013d018e00e806301f5023e03780eb003a023c2db8c7d045a07c483f870b0f461c2438e8e1508a6054428890252256393c2ec413587da39f2047c06f011d040e09b816f042e04d2067c103218e17cc8a8408f81320074150825d0106070c0678183011e06c4091817902c624e212ec5b7013231f412e81b1054607740eb814703a6114c25f81630a221fdc1ca91b902f21e640e8829f131243e482b833f077e076400c86e10da611d44c7899113e2191a151c0eb045a026463e81b104ba04dc0bc82170a220a8c2ac8fb513de262c4bf89ed24a227a2151c10322a2431a150c09900c6020c0e181830a220a540d8812302c605e44c4852b0bc2263214fc1830a2d097691a825c849700cc03642458066070a103c28f040d08362c682450df5072e02881ca82ab0da41a3413581b605bc09a8f4906d2055483b85fd041a38ac1db824a8207163472282f102050a760b18e4f0f360a7214dc28b13490a5e79e811a852b02641364207a0de00fa100cd7d0115050e0a98201040e075c0cf805d0285078e2c3836905fa078c853427b819e446c01f424b9cc2092a0aac0db02de0da47a48ed306620cb40aa427382c6059c0fc42719a1e090479d426f82a6))) (q (q (ReplayFast.packedGroup 6 0x15fc2be86770fe21da43ef85430b6a0a2411c8d5b140e1dfc13b827d06b2286406b840d08c500d601a80fa805303ec000803d01f2010c01480fa80873f340d14037806e03ea020c0fb000201bc01ed1dd034600de2408008805b346c0fa4029844e0002005cff30016097c032400b9fe60884032829100590026004800b0345006600091dd017a00cc2c380a500fa12dc865866f0d0611fc06a400b800247745038029017a04dc0b8801902de00f4005803702be00d402d8f930e061bec3a087310e36356c12b8043027a12f4020842d1fc1010e144803f1dae0a44164403f840608647f04029801600640af800902de3e4c37d871b026e00f400091dd00b63f340a88587014212f48c480288017002c00e40198012068c005801d000204dc07991dd1e0a00946cd805b007a098c0938019060600fc25e80370002477402d803d017a00cc07b86fb0e3601062c38028807f08cc2c39122806b000405e81768033000405e803321ee26c2005c0010016267c8ee400b834600260008009014204dc321863d096100267fe800b008200246ce84051572108c2138d23003a00d400c8b1a806b000405e85e700660624359847f0a56459404a40198002428c02d80bd0032069c01d8def0522394c0a08dd904ae34e40bb401982a2000405e8033006a03dc37d807f097a004e0f8809f1bbe08ea004c01d000202f401980eb163600d40378041081201dc29e8001221605ec02d858d056e116c0b38f690e021ca400484e30a22073c08b8dd9003205b42ed40098002016c01a8f690df61c6c885817b0b1a0adc02080bd0012056401f814f03710026000910b02f60024144800100b636a4009821d04ae356a01fc001017a05640d380fc8033010455c800b003212542564019800202f4019852b0da602ea005c00b065e0c7c00080bd00b604b413b8dd880170004851805b017a3b1401c85e7025a376401f84ad0962002c3598523003100fe084810d06620cac18f8041081208ac5e140399c0a0002004c22d034e0542000c0010011007e05e801e805b34e40114027832608ea00ac1c50326062a008c523033a04cc7e0400f851a003a006c021035d0016261866504a50006000801d000a42ec002910f151a030c0758c7d016a009c00681490246105408d400d801a004422a80150019001663e8027151a001405a8043052611542bb803f007201140d9802d033d011602180b5097a066422a8577052600e4002808906ee00b4122403f951a443c9078043016a026409c8233029200b40598bf500f209c409e8e010e11001602180b508aa0204022870f241e00140a38577026a2a340a44005800a483c27180b50086011438587a308aa061401f8188808b0a4c7438f3b1dda048c019818c808702d422a920f18fa2a340e980fd039215dc1f681e1001a1c240a9824b005a3f5c0ac400d897a15dc22a825b022600343909172807300e40088015802a3c3a013c1f1241e009a01cc17d03c2021a016c02d217605da016c2bf0066452c0d18001003a3a2c0238092804f000400e40078786079c80940018002001c00fcf110549003e045872f1f8500060038001016a007c007802f00a2290474387090dfa3dac8f68c4f1eca30a2007c00f02ed007e00780b5000e01a4036400f801e001c07d400f83e2003c2cf800700021494099801f09023e5c15f855700e5007e00380011eca02d40178081029212f48f686fb1bbe06d2007c0b5005e003c07b86fb0e0e05440a680ea801f001c8548000800f02d40078b1b013e016401a802d000e03a401c4007803e00d405680eb026e001c0738026805b007c0078f11008a00b404f8039806a007c0408099097202b40eb828f1bbe1bec0468103136100b606081e9007212e41f78059039a3c1a00fc01f001e2c6a00fc01f000e0afc2ab826b0459009e06382bf0aae04a48b389ca803f007c7898007057e155c04f802d0346039c11680cf004e06a43f4402d806a02646ad80211dae0a4468f87090dfa040c07b401f83e20a3c04c80eb020601d2007d159000f00cc003801f001e039c7d2819a801f00b40078176805b0fec02180e5012e0ddc0248c14801f003c4d8809a801f00dc0078f0107f6010c615400f87f6010c0838c50800f00cc003801f07f6050c00781771f8e1bec38380ed020a082410d805c801f00dc0078289051a01240a380ab03d1003e04b81d31e020a3c07e80ab00ad001e00f83fb0086019c047801f000e003c1fd8043051a08f2007c01f07f6010c6544007803e0fec0218c51003e001c01b83fb0086337c58d8f01015630aa003c01f07f6010c00385411a05001e09b803d003e0fec021802d009e3f1c1a6821d0e061bec239800f0e62001c17b80f501b630aa027c01f07f6010c109402d803e0fec021825718a204dc01e801f07f6010c7e3834d0e061bec23987310e0e356c17d8021009e03c407a8ee302be087c007802d1a3e0a441bd827e805b336c8548c18803f068c04c8033010a033409b803d05be3694240801f013900060168151045a072c000402d845a000403080b508aa00b413780b50002021404c80cb005e01442db816b05c604cc7d181e3017229041328056805b000405a85b7010a026406c817b01ba020c345850f019205ac853802c8193032429584c90d5225aa06ec09904da05ac099839e81b3) (ReplayFast.packedGroup 5 0xafc2ab80bf03220f9c294824722a607fc09282a905c9006e00880eb002f001c0f880270001004600f8000801f00042f185e1000e0f7c00780bf03220382007c00f000208ec0c981b6801f000411880df001b01ec000400b851a4532003cdab000100160008011073611640038f35000a02dc090801b004219941424005803a0e6c77480fb000a002c0728415032d002e7ab81770736004477480fb1eae001400780071e6a0034144800b1fe61054060400d800a3ba407d8df30e061e943a0839b00223d5c00780071e6a002c00b8ee901f600441cd80071e6a1a247f98023052200348a040238b820b24226825f0181005e2ba84151fe6030412f82b90505003e0d581bd034a065c0e48023051a19cc2bb87b6800b0e6c7ab8ee901f6001c0088459000a003c26186651d9e0074017817703e208ec8fa81ea801f0e6c003852500223cd4014819d0d56379c1dc801700420a1c21485cb080e10a429a812b08090016008839b08b202dc21d80050035001e0088f5700be001c7ab8176800f0e6c11d8f571dd2001c001802a800f067429292411c22001c2928eb7098606742818115248200a40268f570022003c2928eb7033a49040148435227612142d7400f8356008c0d281bd0ce6003a003c5251d6e130c0ce8503022a4904014804d05fe44ec7ab845902be00b4099800703560984011402d816e0242015c02b005a0ca4099815f033a14942818493227600a41248684805b00ac018819d0a4a140c249913b005200b2018c15f0a4a04fc1ed8684805706742928f571dd206ec271827913c227f44cc8a0300562804018807106fe27e2018c6bf070a27ea015c6b703da3cdc0f9402980220e6c774819d05e20c6419183250c06093c2ab81950d560afc09d91b70422149475b8435005209d4015825f13c227f44fc8a03028a1afc35b899913f60e14500402d88b235ea014c2f11c89006e35581ad003500961f780310aee007403f8d2080330064019401b877202c200cc0bd0001002607d80012222010407d8029006a00640008459098a069c6f7805b00760bd400483691f060acc157815d23ba3c8423481a31bb204048d5827d049a1a6c00e81f104762c6c13481ea803300d407d800908e6000400e836902ce00f42c38fa505fa0a14012801b015200dc0d18f930ef21c0429e879d003200b4057403780023e940738036807b03ec004800123ba12040d1403780b6015476d80d3140e0ee40539194806b007401a82730052010407d800908e600dc0d18f930e021c143ce8151097a43e426f851d02ae00242398779013e185425e800123ba164c56a800908e6016c05e844d241a)) (q (ReplayFast.packedGroup 4 0x14546801d000603ac0048067054a001c58d800301d60024029802f001e097c7888ef50dfe1be403581170e061cc4144804b09023a6c204803f085214f414080010476002c0f84007800603ac0048067010a0054017807f0072003c00280f9090200447b487030df61f1411d81f100263f0c2678960800b000c075811d0011000e00281a30746000c0d180058032105407d40038006031400e4003801e006407d8003005e01fc0028481026639d412a8f1103e204c41468b1b0e061bec3988013007e0032001c0070005005600380d08023001c2f34001856e0002007c00702ed00367268000800f00040068de30022000400a800d000a1eac0038085001e02f407d823b03e20544116809f051e12fc0b28024802b2c6c000800d01ce056a006c0eb002a01bc006823a802b005400b400d8002001c2db80850326003200ac001002a17840378007001e02f407d81f102a203ac0f584bd0ce6147411f40158b1a397400085391cc9001e003801c801f426c0038001002a003c86f8062801f426c007401581de0002007c0011c6a00040778001010a003c05e80fb0a5611fc00f85e50036005405184b90d16084c11e8673047d007e86f800080370004007814b02fe064c0ec4015800200540ee400d803e0032007c00f0042426c00d40218002) (ReplayFast.packedGroup 0 0x13e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25371 : (runProg 6 (evenMask 217) (s25371,get4 s25371 0) p25371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h46 h52 h56 h74 h85 h86 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3976 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z829,(R Z5413 u56 56),Z829,Z829⟩,⟨Z1755,Z7333,Z1755,Z1755⟩,(R u121 Z2940 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4292,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R Z6156 u52 52) u116 116),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z7561 u52 52) u116 116),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u94 Z3197 94)⟩,⟨⟨(R u27 Z531 27),Z4632,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1344 94),Z6767,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2430,(R (R Z7845 u52 52) u116 116),Z2430,Z2430⟩,Z3376⟩,⟨⟨Z728,Z5036,Z728,Z728⟩,⟨(R u94 Z1538 94),(R (R Z6978 u52 52) u116 116),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u101 Z2729 101),Z3668⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4035 u8 8) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5506 u86 86),Z909,Z909⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7374 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z324 u8 8),(R Z4368 u86 86),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1177 85),(R Z6368 u99 99),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2259 108),(R Z7665 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3246⟩,⟨⟨(R Z590 u44 44),(R Z4696 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1382 91),(R Z6820 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2460 u44 44),Z3449⟩,⟨⟨Z761,(R Z5090 u86 86),Z761,Z761⟩,⟨(R u27 Z1566 27),(R Z7014 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2778 u38 38),Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z954 27),(R Z5812 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1958,(R Z7463 u104 104),Z1958,Z1958⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z390,Z4452,Z390,Z390⟩,⟨Z1202,(R (R (R Z6587 u52 52) u99 99) u116 116),Z1202,Z1202⟩,⟨(R u101 Z2313 101),(R Z7747 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3276⟩,⟨⟨(R u108 Z611 108),(R Z4759 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1401 27),Z6876,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2560,Z3550⟩,⟨⟨Z783,Z5135,Z783,Z783⟩,⟨Z1615,(R Z7087 u104 104),Z1615,Z1615⟩,(R Z2830 u56 56),Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4204,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1011 u52 52),(R Z5999 u104 104),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u57 Z2067 57),Z7526,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z447 65),Z4532,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1247,(R Z6626 u104 104),Z1247,Z1247⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R (R Z7793 u52 52) u99 99) u116 116),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3307⟩,⟨⟨Z673,(R (R Z4872 u8 8) u56 56),Z673,Z673⟩,⟨(R (R Z1469 u21 21) u30 30),Z6922,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,Z2594,Z3593⟩,⟨⟨Z813,(R Z5204 u56 56),Z813,Z813⟩,⟨(R u94 Z1648 94),(R Z7147 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2894,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3992 u8 8) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z866 65),(R Z5452 u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1762 u100 100),(R Z7353 u99 99),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4308,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1107,(R Z6262 u104 104),Z1107,Z1107⟩,⟨(R Z2193 u44 44),(R Z7644 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3211⟩,⟨⟨(R u91 Z548 91),Z4648,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1351 94),(R (R Z6775 u52 52) u116 116),(R u94 Z1351 94),(R u94 Z1351 94)⟩,Z2434,Z3384⟩,⟨⟨Z744,Z5066,Z744,Z744⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z6997 u52 52) u116 116),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,(R u101 Z2738 101),Z3692⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4048 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R Z5703 u56 56),Z924,Z924⟩,⟨(R u101 Z1892 101),(R (R Z7392 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z346,Z4396,Z346,Z346⟩,⟨Z1182,(R (R Z6478 u52 52) u116 116),Z1182,Z1182⟩,⟨(R u108 Z2268 108),(R (R Z7683 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3258⟩,⟨⟨Z596,(R Z4712 u56 56),Z596,Z596⟩,⟨(R u91 Z1387 91),(R Z6840 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2480 108),Z3472⟩,⟨⟨Z766,(R Z5099 u86 86),Z766,Z766⟩,⟨(R u91 Z1580 91),(R (R Z7031 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2796,Z3758⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4132 u86 86),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z971 91),(R Z5848 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1962 37),(R Z7467 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z401 u104 104),Z4468,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6596 u99 99),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2322 101),(R (R Z7764 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3292⟩,⟨⟨Z640,(R (R Z4780 u8 8) u56 56),Z640,Z640⟩,⟨(R u91 Z1421 91),(R (R Z6880 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2574,Z3566⟩,⟨⟨Z790,Z5159,Z790,Z790⟩,⟨(R Z1629 u30 30),Z7113,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2839,Z3818⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4224,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1018,Z6022,Z1018,Z1018⟩,⟨(R u121 Z2100 121),(R (R Z7531 u99 99) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z499 74),Z4548,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6692 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2392,(R (R (R Z7808 u52 52) u104 104) u116 116),Z2392,Z2392⟩,Z3312⟩,⟨⟨(R u74 Z698 74),(R Z4886 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z6938 u104 104),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R Z2619 u52 52),Z3613⟩,⟨⟨Z817,Z5262,Z817,Z817⟩,⟨Z1657,(R Z7151 u104 104),Z1657,Z1657⟩,(R Z2909 u104 104),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4008 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,(R Z5479 u86 86),Z894,Z894⟩,⟨Z1791,Z7360,Z1791,Z1791⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z295 u69 69),(R Z4327 u86 86),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1148,(R Z6318 u104 104),Z1148,Z1148⟩,⟨(R u108 Z2200 108),Z7650,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3233⟩,⟨⟨(R u91 Z557 91),Z4664,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1365 27),(R (R Z6789 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u46 Z2439 46),Z3432⟩,⟨⟨Z752,Z5072,Z752,Z752⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z7004 u99 99),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,(R u101 (R u85 Z2746 85) 101),Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4064 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z931 u86 86),Z5736,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1898 101),(R Z7425 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z350 u69 69),Z4412,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1187 85),(R Z6540 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R (R Z7737 u52 52) u99 99) u116 116),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3263⟩,⟨⟨(R u74 Z603 74),Z4728,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1392 91),(R (R Z6848 u99 99) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u57 Z2499 57),Z3495⟩,⟨⟨Z772,Z5106,Z772,Z772⟩,⟨(R u91 Z1590 91),Z7054,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2803 u86 86),Z3778⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4156,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z5852,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),(R (R Z7484 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z405 u104 104),Z4492,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1233,(R Z6611 u104 104),Z1233,Z1233⟩,⟨(R u46 Z2341 46),(R (R Z7773 u99 99) u104 104),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3297⟩,⟨⟨Z647,(R (R (R Z4809 u8 8) u56 56) u86 86),Z647,Z647⟩,⟨(R u91 Z1425 91),Z6891,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2586,Z3572⟩,⟨⟨(R Z801 u8 8),(R Z5174 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1634 94),(R (R Z7133 u52 52) u116 116),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2853,Z3833⟩⟩,⟨⟨⟨Z184,Z4244,Z184,Z184⟩,⟨Z1029,(R Z6068 u99 99),Z1029,Z1029⟩,⟨Z2112,(R Z7537 u99 99),Z2112,Z2112⟩,(R u46 Z3166 46)⟩,⟨⟨(R u74 Z507 74),Z4600,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6719,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2403,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2403,Z2403⟩,Z3316⟩,⟨⟨(R u94 Z705 94),(R (R Z4899 u8 8) u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u85 Z1488 85),(R Z6950 u99 99),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R (R Z2645 u99 99) u116 116),Z3619⟩,⟨⟨Z821,(R Z5308 u56 56),Z821,Z821⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7168 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 Z2929 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4024 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,(R Z5500 u86 86),Z904,Z904⟩,⟨(R u36 Z1831 36),(R Z7368 u99 99),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2953 57)⟩,⟨⟨Z300,(R Z4348 u86 86),Z300,Z300⟩,⟨(R Z1170 u21 21),(R (R Z6334 u52 52) u116 116),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2252 108),(R Z7658 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3239⟩,⟨⟨(R Z586 u10 10),(R Z4680 u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1378 91),(R Z6798 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u46 Z2449 46),Z3439⟩,⟨⟨Z757,(R Z5084 u56 56),Z757,Z757⟩,⟨(R u27 Z1559 27),(R Z7008 u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2771,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z935 u86 86),(R Z5749 u56 56),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1937 101),(R Z7445 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z382,Z4428,Z382,Z382⟩,⟨Z1193,(R (R Z6570 u99 99) u104 104),Z1193,Z1193⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z7743 u104 104),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3268⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4751 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1397 27),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2529 121),Z3536⟩,⟨⟨Z776,Z5113,Z776,Z776⟩,⟨(R u91 Z1597 91),(R (R Z7064 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2821,Z3787⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4175 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z990,(R Z5871 u56 56),Z990,Z990⟩,⟨(R u101 Z1999 101),(R Z7504 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4512,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1237,(R (R (R Z6615 u52 52) u104 104) u116 116),Z1237,Z1237⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z7788 u99 99),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3301⟩,⟨⟨(R Z668 u69 69),(R (R Z4855 u8 8) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1429 91),(R (R Z6897 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2590 u116 116),Z3578⟩,⟨⟨Z809,(R Z5188 u56 56),Z809,Z809⟩,⟨Z1642,(R (R (R Z7141 u52 52) u99 99) u116 116),Z1642,Z1642⟩,Z2857,Z3854⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4264,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1038 u116 116),(R Z6135 u99 99),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z2145 108),(R Z7544 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3186⟩,⟨⟨(R u74 Z511 74),Z4616,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R (R Z1328 u10 10) u30 30),(R (R Z6727 u52 52) u116 116),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨Z2418,(R Z7816 u104 104),Z2418,Z2418⟩,Z3353⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R Z4903 u8 8),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u94 Z1530 94),Z6958,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u37 Z2706 37),Z3641⟩,⟨⟨Z825,(R Z5359 u56 56),Z825,Z825⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7311 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2933 121),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3980 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z830,(R Z5414 u56 56),Z830,Z830⟩,⟨(R Z1759 u100 100),(R Z7334 u99 99),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4297 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z6256,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z7562 u52 52) u116 116),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u94 Z3199 94)⟩,⟨⟨(R u91 Z541 91),(R Z4636 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 (R u74 Z1345 74) 94),Z6769,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2431,(R (R Z7849 u52 52) u116 116),Z2431,Z2431⟩,Z3378⟩,⟨⟨Z733,(R Z5052 u56 56),Z733,Z733⟩,⟨(R u94 Z1539 94),(R Z6992 u99 99),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u101 Z2732 101),Z3670⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4036 u8 8) u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,(R Z5508 u86 86),Z911,Z911⟩,⟨(R u101 Z1889 101),(R Z7375 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z332,Z4372,Z332,Z332⟩,⟨(R u85 Z1178 85),(R Z6370 u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2261 108),(R (R Z7678 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3247⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4700,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1383 91),(R Z6821 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2467 108),Z3465⟩,⟨⟨Z763,(R Z5095 u86 86),Z763,Z763⟩,⟨(R u27 Z1570 27),(R Z7015 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2779 u38 38) u56 56),Z3754⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4116,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z964 91),(R Z5813 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1959 37),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z391,(R Z4456 u56 56),Z391,Z391⟩,⟨Z1203,(R (R (R Z6588 u52 52) u99 99) u116 116),Z1203,Z1203⟩,⟨(R u101 Z2316 101),(R (R Z7759 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3277⟩,⟨⟨Z618,(R (R Z4764 u8 8) u56 56),Z618,Z618⟩,⟨(R u27 Z1402 27),Z6877,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2563 u52 52),Z3551⟩,⟨⟨Z784,Z5136,Z784,Z784⟩,⟨Z1626,(R (R Z7091 u52 52) u116 116),Z1626,Z1626⟩,(R Z2831 u56 56),Z3814⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4208,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1013 u52 52),(R Z6000 u104 104),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z2086,(R (R Z7527 u52 52) u116 116),Z2086,Z2086⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z488 74),Z4536,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1248 u86 86),(R Z6628 u104 104),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2382,(R Z7794 u99 99),Z2382,Z2382⟩,Z3308⟩,⟨⟨(R u46 Z675 46),(R (R Z4879 u8 8) u56 56),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R Z1470 u30 30),(R Z6923 u99 99),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2613,Z3594⟩,⟨⟨Z814,(R Z5213 u86 86),Z814,Z814⟩,⟨Z1649,(R (R (R Z7148 u52 52) u104 104) u116 116),Z1649,Z1649⟩,Z2900,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3996 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z5460 u56 56) u86 86),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1763,(R Z7354 u104 104),Z1763,Z1763⟩,Z2946⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4312,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1108,(R Z6264 u104 104),Z1108,Z1108⟩,⟨(R Z2194 u44 44),Z7647,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3219⟩,⟨⟨(R u91 Z550 91),Z4652,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 (R u74 Z1352 74) 94),Z6779,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,Z2435,Z3386⟩,⟨⟨Z747,Z5067,Z747,Z747⟩,⟨(R u94 Z1549 94),Z6998,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u101 Z2740 101),Z3694⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z5732,Z925,Z925⟩,⟨(R u101 Z1894 101),(R (R Z7393 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z347 u69 69),Z4400,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1183,(R (R Z6480 u52 52) u116 116),Z1183,Z1183⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z7684 u52 52) u116 116),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3259⟩,⟨⟨(R u108 Z598 108),(R Z4716 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1388 91),Z6843,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2485 u104 104) u110 110),Z3475⟩,⟨⟨Z768,(R Z5100 u86 86),Z768,Z768⟩,⟨(R u91 Z1584 91),(R (R Z7032 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2800,Z3763⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4140,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z973 91),(R Z5849 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),(R (R Z7479 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R Z402 u104 104),Z4472,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6600 u99 99),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2325 u110 110),(R (R Z7765 u52 52) u116 116),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3293⟩,⟨⟨Z642,(R Z4792 u8 8),Z642,Z642⟩,⟨(R u91 Z1422 91),Z6881,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2577,Z3568⟩,⟨⟨Z793,Z5163,Z793,Z793⟩,⟨(R Z1630 u30 30),(R (R Z7114 u52 52) u116 116),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2840,Z3823⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4228,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1021,Z6046,Z1021,Z1021⟩,⟨(R u121 Z2102 121),(R Z7534 u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z501 74),Z4552,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6694 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2395,(R Z7809 u104 104),Z2395,Z2395⟩,Z3313⟩,⟨⟨(R u94 Z700 94),(R Z4888 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z6942 u52 52) u116 116),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R (R Z2641 u99 99) u116 116),Z3614⟩,⟨⟨Z818,(R Z5281 u56 56),Z818,Z818⟩,⟨Z1659,(R (R Z7163 u52 52) u116 116),Z1659,Z1659⟩,(R (R Z2910 u104 104) u116 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4016 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,(R Z5480 u86 86),Z896,Z896⟩,⟨(R u36 Z1819 36),(R (R Z7362 u99 99) u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z4328 u86 86),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1158,(R Z6319 u104 104),Z1158,Z1158⟩,⟨(R u108 Z2203 108),(R (R Z7652 u99 99) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3234⟩,⟨⟨(R u91 Z558 91),Z4668,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1371 27),Z6794,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2443,Z3433⟩,⟨⟨Z753,(R Z5073 u86 86),Z753,Z753⟩,⟨Z1553,(R (R (R Z7005 u52 52) u99 99) u116 116),Z1553,Z1553⟩,Z2753,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z932 u86 86),Z5737,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1899 101),(R Z7426 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2998⟩,⟨⟨(R Z352 u69 69),Z4416,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1188 85),(R (R Z6554 u52 52) u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7738 u99 99),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3264⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4732,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1393 91),(R Z6851 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2516 121),Z3508⟩,⟨⟨Z773,Z5107,Z773,Z773⟩,⟨(R u91 Z1591 91),Z7056,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2804 u86 86),Z3780⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z982 91),(R Z5858 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),(R (R Z7485 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3105⟩,⟨⟨Z406,(R Z4500 u56 56),Z406,Z406⟩,⟨Z1234,(R Z6612 u104 104),Z1234,Z1234⟩,⟨(R u46 Z2342 46),(R (R Z7774 u99 99) u104 104),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3298⟩,⟨⟨Z656,(R (R Z4811 u8 8) u86 86),Z656,Z656⟩,⟨(R u91 Z1426 91),(R Z6892 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2587,Z3574⟩,⟨⟨Z805,Z5181,Z805,Z805⟩,⟨(R u94 Z1635 94),Z7135,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2854,Z3835⟩⟩,⟨⟨⟨Z188,Z4248,Z188,Z188⟩,⟨Z1032,(R Z6070 u104 104),Z1032,Z1032⟩,⟨Z2117,(R Z7541 u104 104),Z2117,Z2117⟩,(R u46 Z3172 46)⟩,⟨⟨(R u74 Z508 74),Z4604,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6721,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2404,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2404,Z2404⟩,Z3337⟩,⟨⟨(R u74 Z708 74),(R (R Z4900 u8 8) u56 56),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u85 Z1493 85),(R Z6951 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2646 u99 99),Z3620⟩,⟨⟨Z822,(R Z5309 u56 56),Z822,Z822⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7169 u52 52) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2930 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,(R (R Z5503 u56 56) u86 86),Z905,Z905⟩,⟨(R u37 Z1879 37),(R Z7369 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z321 u8 8),(R (R Z4356 u56 56) u86 86),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1174 u21 21),(R (R Z6336 u52 52) u116 116),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2253 108),(R Z7662 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3240⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4684,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),(R (R Z6802 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u46 Z2450 46),Z3441⟩,⟨⟨Z758,Z5085,Z758,Z758⟩,⟨(R u27 Z1560 27),(R Z7011 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2774 u38 38) u56 56),Z3743⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5796,Z936,Z936⟩,⟨(R u101 Z1938 101),(R (R Z7449 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z384,Z4436,Z384,Z384⟩,⟨Z1194,(R (R Z6571 u99 99) u104 104),Z1194,Z1194⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3270⟩,⟨⟨Z608,(R Z4752 u8 8),Z608,Z608⟩,⟨(R u27 Z1398 27),(R Z6860 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2537,Z3540⟩,⟨⟨Z777,Z5114,Z777,Z777⟩,⟨(R u91 Z1598 91),(R (R Z7078 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2824,Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4180,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,(R Z5994 u99 99),Z995,Z995⟩,⟨(R u101 Z2000 101),(R (R Z7508 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4520,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1244,(R (R (R Z6616 u52 52) u104 104) u116 116),Z1244,Z1244⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z7789 u99 99),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3302⟩,⟨⟨(R Z669 u69 69),(R Z4856 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1430 91),Z6899,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2591 u116 116),Z3579⟩,⟨⟨Z810,(R Z5189 u56 56),Z810,Z810⟩,⟨(R u94 Z1644 94),(R Z7142 u99 99),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2858,Z3858⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4272,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1040 u116 116),(R Z6136 u99 99),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z7545 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u94 Z3188 94)⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R Z1329 u30 30),Z6738,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2424,(R Z7817 u104 104),Z2424,Z2424⟩,Z3372⟩,⟨⟨Z724,(R Z4906 u86 86),Z724,Z724⟩,⟨(R u94 Z1532 94),Z6972,(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u37 Z2708 37),Z3642⟩,⟨⟨Z826,(R Z5369 u56 56),Z826,Z826⟩,⟨Z1712,(R Z7312 u104 104),Z1712,Z1712⟩,(R u121 Z2934 121),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3984 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z859 65),(R (R Z5427 u56 56) u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1760 u100 100),(R Z7335 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2942 121)⟩,⟨⟨Z247,(R Z4300 u56 56),Z247,Z247⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z6257 u99 99),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u74 Z2163 74),(R (R Z7563 u52 52) u116 116),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u91 Z544 91),Z4640,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1347 74),(R Z6770 u99 99),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2432,(R (R Z7850 u52 52) u116 116),Z2432,Z2432⟩,Z3380⟩,⟨⟨Z739,(R Z5053 u56 56),Z739,Z739⟩,⟨(R u94 Z1542 94),(R Z6993 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u101 Z2734 101),Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4040 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,(R Z5648 u56 56),Z913,Z913⟩,⟨(R u101 Z1890 101),(R Z7376 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z334,Z4380,Z334,Z334⟩,⟨Z1180,Z6456,Z1180,Z1180⟩,⟨(R u108 Z2262 108),Z7680,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3251⟩,⟨⟨(R u74 Z592 74),Z4704,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1384 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u108 Z2468 108),Z3469⟩,⟨⟨Z764,(R Z5096 u86 86),Z764,Z764⟩,⟨(R u27 Z1571 27),(R (R Z7027 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2790,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),Z5841,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1960 37),(R Z7465 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z393,Z4460,Z393,Z393⟩,⟨Z1206,(R Z6590 u99 99),Z1206,Z1206⟩,⟨(R u101 Z2317 101),Z7761,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3280⟩,⟨⟨Z621,(R Z4765 u8 8),Z621,Z621⟩,⟨(R u27 Z1403 27),(R (R Z6878 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2565 u52 52),Z3563⟩,⟨⟨Z787,Z5137,Z787,Z787⟩,⟨(R Z1627 u30 30),(R Z7109 u99 99),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2834,Z3816⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4212,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1014 u52 52),(R (R Z6014 u52 52) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u121 Z2093 121),Z7528,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z497 74),(R Z4540 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1251 u86 86),(R (R Z6676 u52 52) u116 116),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2388,(R Z7795 u99 99),Z2388,Z2388⟩,Z3310⟩,⟨⟨(R u46 Z680 46),(R Z4883 u8 8),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z6924 u104 104),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R Z2616 u52 52),Z3595⟩,⟨⟨Z815,(R Z5216 u86 86),Z815,Z815⟩,⟨Z1651,(R Z7149 u104 104),Z1651,Z1651⟩,(R (R Z2906 u104 104) u116 116),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4000 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5473 u86 86),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u36 Z1773 36),Z7357,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z272 u38 38),(R Z4316 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1111,(R (R Z6278 u52 52) u116 116),Z1111,Z1111⟩,⟨(R Z2195 u44 44),(R (R Z7648 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3220⟩,⟨⟨(R u91 Z554 91),Z4656,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),Z6781,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u46 Z2437 46),Z3388⟩,⟨⟨Z749,(R Z5069 u56 56),Z749,Z749⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6999,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u101 (R u85 Z2742 85) 101),Z3696⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨Z929,(R Z5734 u56 56),Z929,Z929⟩,⟨(R u101 Z1895 101),(R Z7403 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z348 u69 69),Z4404,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1184,(R Z6536 u99 99),Z1184,Z1184⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z7733 u99 99) u104 104),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3260⟩,⟨⟨(R u108 Z600 108),(R Z4720 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1389 91),(R (R Z6844 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2488,Z3489⟩,⟨⟨Z770,(R Z5101 u86 86),Z770,Z770⟩,⟨(R u91 Z1585 91),(R (R Z7033 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2801 u86 86),Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4144,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z977 91),Z5850,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),Z7482,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z403 u104 104),Z4480,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6609 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u46 Z2332 46),(R (R Z7771 u99 99) u104 104),(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3295⟩,⟨⟨Z643,(R (R Z4795 u8 8) u56 56),Z643,Z643⟩,⟨(R u91 Z1423 91),Z6887,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2584,Z3569⟩,⟨⟨Z796,(R Z5168 u56 56),Z796,Z796⟩,⟨Z1631,Z7116,Z1631,Z1631⟩,Z2841,Z3824⟩⟩,⟨⟨⟨Z173,Z4232,Z173,Z173⟩,⟨Z1026,Z6064,Z1026,Z1026⟩,⟨(R u121 Z2106 121),(R (R (R Z7535 u52 52) u99 99) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3155⟩,⟨⟨(R u74 Z504 74),Z4592,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6696 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2398,(R Z7810 u104 104),Z2398,Z2398⟩,Z3314⟩,⟨⟨(R u74 Z702 74),(R (R Z4894 u8 8) u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u94 Z1483 94),Z6945,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R Z2642 u116 116),Z3615⟩,⟨⟨Z819,Z5292,Z819,Z819⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7165,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2911 u104 104) u116 116),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4020 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,(R (R Z5490 u56 56) u86 86),Z898,Z898⟩,⟨(R u36 Z1822 36),(R (R (R Z7366 u52 52) u99 99) u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z4336 u86 86),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1167,(R Z6320 u104 104),Z1167,Z1167⟩,⟨(R Z2222 u99 99),(R (R (R Z7656 u52 52) u99 99) u116 116),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3236⟩,⟨⟨Z560,Z4672,Z560,Z560⟩,⟨(R u27 Z1374 27),Z6796,(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2444,Z3434⟩,⟨⟨Z754,Z5074,Z754,Z754⟩,⟨(R u27 Z1554 27),(R Z7006 u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2758,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4072,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,(R Z5747 u56 56),Z933,Z933⟩,⟨(R u101 Z1901 101),(R (R Z7430 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z380,Z4420,Z380,Z380⟩,⟨(R u85 Z1189 85),(R (R Z6556 u52 52) u116 116),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7739 u99 99),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3265⟩,⟨⟨(R u74 Z605 74),(R Z4744 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1394,(R (R (R Z6852 u52 52) u99 99) u116 116),Z1394,Z1394⟩,(R u121 Z2519 121),Z3510⟩,⟨⟨Z774,Z5110,Z774,Z774⟩,⟨(R u91 Z1592 91),(R Z7059 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2805 u86 86),Z3784⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4164,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z985,(R Z5869 u56 56),Z985,Z985⟩,⟨(R u37 Z1974 37),Z7502,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z417 1),Z4504,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1235,(R (R (R Z6613 u52 52) u104 104) u116 116),Z1235,Z1235⟩,⟨(R u46 Z2345 46),(R (R Z7775 u99 99) u104 104),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3299⟩,⟨⟨(R Z665 u69 69),(R (R Z4822 u8 8) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1427 91),(R Z6893 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2588 u116 116),Z3575⟩,⟨⟨Z807,Z5182,Z807,Z807⟩,⟨(R u94 Z1636 94),(R (R Z7137 u99 99) u104 104),(R u94 Z1636 94),(R u94 Z1636 94)⟩,Z2855,Z3837⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4252,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1036,(R (R Z6086 u52 52) u116 116),Z1036,Z1036⟩,⟨(R u46 Z2134 46),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u74 Z509 74),(R Z4608 u56 56),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6722 u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2406,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2406,Z2406⟩,Z3339⟩,⟨⟨(R u94 (R u74 Z709 74) 94),(R Z4901 u8 8),(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u94 Z1527 94),Z6954,(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2700,Z3633⟩,⟨⟨Z823,(R Z5318 u86 86),Z823,Z823⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7303 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2931 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,(R (R Z5504 u56 56) u86 86),Z906,Z906⟩,⟨(R u37 Z1880 37),(R Z7372 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z322 u8 8),(R Z4360 u86 86),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1175 85),Z6355,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2255 108),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3241⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4688,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1380 91),Z6805,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u46 Z2451 46),Z3443⟩,⟨⟨Z759,Z5086,Z759,Z759⟩,⟨(R u27 Z1564 27),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2776 u38 38) u56 56),Z3746⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4100,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z941 27),Z5805,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1941 101),(R (R Z7453 u99 99) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z385,Z4444,Z385,Z385⟩,⟨Z1199,(R (R (R Z6585 u52 52) u99 99) u116 116),Z1199,Z1199⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z7745 u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3271⟩,⟨⟨(R u108 Z609 108),(R (R Z4753 u8 8) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1399 27),(R Z6861 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2541,Z3545⟩,⟨⟨Z778,(R Z5123 u56 56),Z778,Z778⟩,⟨Z1606,Z7085,Z1606,Z1606⟩,(R Z2827 u56 56),Z3791⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1000,(R Z5997 u104 104),Z1000,Z1000⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z7522 u99 99),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4524,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1245,(R Z6620 u104 104),Z1245,Z1245⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R (R Z7791 u52 52) u99 99) u116 116),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3304⟩,⟨⟨(R Z670 u69 69),(R Z4857 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1446,Z6918,Z1446,Z1446⟩,Z2592,Z3589⟩,⟨⟨Z811,Z5190,Z811,Z811⟩,⟨(R u94 Z1646 94),(R Z7143 u99 99),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2887,Z3859⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4280,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1041 u116 116),(R Z6138 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u74 Z2152 74),(R (R Z7557 u52 52) u116 116),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u94 Z3193 94)⟩,⟨⟨(R u27 Z518 27),Z4624,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R Z6744 u52 52) u116 116),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2427,(R (R Z7843 u52 52) u116 116),Z2427,Z2427⟩,Z3373⟩,⟨⟨Z726,(R Z4917 u56 56),Z726,Z726⟩,⟨(R u94 Z1533 94),(R Z6973 u99 99),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u37 Z2712 37),Z3661⟩,⟨⟨Z827,(R Z5399 u56 56),Z827,Z827⟩,⟨(R u36 Z1726 36),Z7315,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u121 Z2936 121),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3988 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5445 u86 86),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1761 u100 100),(R (R Z7339 u52 52) u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4304,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6260 u99 99),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2170,(R Z7643 u99 99),Z2170,Z2170⟩,(R Z3205 u110 110)⟩,⟨⟨(R u91 Z546 91),Z4644,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R Z6771 u104 104),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2433,(R (R Z7851 u52 52) u116 116),Z2433,Z2433⟩,Z3382⟩,⟨⟨Z742,Z5059,Z742,Z742⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6996,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,(R u101 (R u85 Z2736 85) 101),Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4044 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z918,(R Z5676 u56 56),Z918,Z918⟩,⟨(R u101 Z1891 101),(R (R Z7388 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z336,Z4388,Z336,Z336⟩,⟨Z1181,(R Z6462 u104 104),Z1181,Z1181⟩,⟨(R u108 Z2265 108),(R (R Z7682 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3257⟩,⟨⟨(R u74 Z593 74),Z4708,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1385 91),(R Z6839 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2471,Z3470⟩,⟨⟨Z765,(R (R Z5098 u56 56) u86 86),Z765,Z765⟩,⟨(R u27 Z1572 27),Z7029,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2791,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z970 91),(R Z5847 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1961 37),(R Z7466 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z3074 u52 52)⟩,⟨⟨Z396,Z4464,Z396,Z396⟩,⟨Z1212,(R Z6592 u99 99),Z1212,Z1212⟩,⟨(R u101 Z2320 101),(R (R Z7763 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3283⟩,⟨⟨Z639,(R Z4766 u8 8),Z639,Z639⟩,⟨(R u27 Z1404 27),(R (R Z6879 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2573,Z3564⟩,⟨⟨Z789,(R Z5144 u56 56),Z789,Z789⟩,⟨(R Z1628 u30 30),(R Z7110 u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2837,Z3817⟩⟩,⟨⟨⟨Z141,Z4220,Z141,Z141⟩,⟨Z1016,(R (R Z6016 u52 52) u116 116),Z1016,Z1016⟩,⟨(R u121 Z2096 121),Z7529,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z498 74),Z4544,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1253 u86 86),(R (R Z6690 u52 52) u116 116),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2389,(R Z7796 u99 99),Z2389,Z2389⟩,Z3311⟩,⟨⟨(R u46 Z686 46),(R (R Z4885 u8 8) u56 56),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u94 Z1476 94),(R (R Z6928 u52 52) u116 116),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R Z2618 u52 52),Z3596⟩,⟨⟨Z816,(R Z5220 u86 86),Z816,Z816⟩,⟨Z1652,(R Z7150 u104 104),Z1652,Z1652⟩,(R (R Z2908 u104 104) u116 116),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4004 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z883,(R Z5478 u86 86),Z883,Z883⟩,⟨(R u36 Z1775 36),(R (R Z7358 u52 52) u116 116),(R u36 Z1775 36),(R u36 Z1775 36)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z4320 u86 86),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1114,(R Z6317 u104 104),Z1114,Z1114⟩,⟨(R u108 Z2197 108),Z7649,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3232⟩,⟨⟨(R u91 Z555 91),(R Z4660 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1364 27),(R Z6785 u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u46 Z2438 46),Z3390⟩,⟨⟨Z751,Z5070,Z751,Z751⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z7001 u99 99) u104 104),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,(R u101 (R u85 Z2745 85) 101),Z3706⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4060,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z930 u86 86),Z5735,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1896 101),(R (R Z7407 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z349 u69 69),(R Z4408 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1186 85),(R Z6538 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2272 108),(R Z7736 u99 99),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3262⟩,⟨⟨(R u74 Z602 74),Z4724,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1390 91),Z6846,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u57 Z2490 57),Z3491⟩,⟨⟨Z771,Z5103,Z771,Z771⟩,⟨(R u91 Z1586 91),Z7034,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2802 u86 86),Z3776⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,⟨(R u91 Z979 91),Z5851,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1971 37),(R (R Z7483 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z404 u104 104),Z4488,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1232,(R Z6610 u104 104),Z1232,Z1232⟩,⟨(R u46 Z2335 46),(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3296⟩,⟨⟨Z644,(R (R Z4807 u8 8) u86 86),Z644,Z644⟩,⟨(R u91 Z1424 91),Z6889,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2585,Z3570⟩,⟨⟨(R Z799 u8 8),Z5172,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1632 u30 30),(R Z7129 u104 104),(R Z1632 u30 30),(R Z1632 u30 30)⟩,Z2850,Z3830⟩⟩,⟨⟨⟨Z178,(R Z4240 u56 56),Z178,Z178⟩,⟨Z1027,(R Z6065 u99 99),Z1027,Z1027⟩,⟨(R u121 Z2109 121),(R Z7536 u99 99),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3158⟩,⟨⟨(R u74 Z506 74),Z4596,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6700 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2401,(R Z7811 u104 104),Z2401,Z2401⟩,Z3315⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R (R Z4898 u8 8) u56 56),(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u85 Z1487 85),Z6949,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2644 u99 99) u116 116),Z3616⟩,⟨⟨Z820,(R Z5299 u56 56),Z820,Z820⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7167 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2923 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4023 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,(R (R Z5495 u56 56) u86 86),Z901,Z901⟩,⟨(R u36 Z1825 36),(R Z7367 u99 99),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z4344 u86 86),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R Z1169 u21 21),Z6332,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2250 108),(R Z7657 u99 99),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3237⟩,⟨⟨Z565,Z4676,Z565,Z565⟩,⟨(R u27 Z1377 27),(R Z6797 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2445,Z3437⟩,⟨⟨Z755,Z5076,Z755,Z755⟩,⟨(R u27 Z1558 27),(R Z7007 u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2762,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z934 u86 86),(R Z5748 u56 56),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7431,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z381,Z4424,Z381,Z381⟩,⟨(R u85 Z1190 85),(R (R Z6569 u99 99) u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2276,(R Z7740 u99 99),Z2276,Z2276⟩,Z3267⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z4747 u8 8) u56 56),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1395 27),(R Z6858 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2523 121),Z3512⟩,⟨⟨Z775,Z5112,Z775,Z775⟩,⟨(R u91 Z1596 91),(R Z7060 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2806,Z3786⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4168,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R Z5870 u56 56),Z989,Z989⟩,⟨(R u101 Z1998 101),(R Z7503 u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z424 1),Z4508,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1236,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1236,Z1236⟩,⟨(R u46 Z2348 46),(R (R (R Z7787 u52 52) u99 99) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3300⟩,⟨⟨(R Z666 u69 69),(R (R Z4845 u8 8) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1428 91),Z6896,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2589 u116 116),Z3577⟩,⟨⟨Z808,(R Z5187 u56 56),Z808,Z808⟩,⟨Z1640,(R Z7140 u99 99),Z1640,Z1640⟩,Z2856,Z3841⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4256 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1037 u116 116),(R (R Z6088 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z7543 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u74 Z510 74),Z4612,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1307,(R Z6723 u104 104),Z1307,Z1307⟩,⟨Z2414,(R Z7815 u104 104),Z2414,Z2414⟩,Z3341⟩,⟨⟨(R u94 Z711 94),(R Z4902 u8 8),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1529 94),(R (R Z6955 u52 52) u116 116),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u37 Z2703 37),Z3635⟩,⟨⟨Z824,(R Z5325 u86 86),Z824,Z824⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7310,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2932 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4033 u8 8) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R Z5505 u56 56) u86 86),Z908,Z908⟩,⟨(R u37 Z1885 37),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z323 u8 8),(R Z4364 u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1176 85),(R Z6366 u99 99),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2256 108),(R Z7664 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3245⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4692,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1381 91),Z6819,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2455,Z3446⟩,⟨⟨Z760,Z5087,Z760,Z760⟩,⟨(R u27 Z1565 27),(R Z7013 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2777 u38 38) u56 56),Z3749⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4108 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z945 27),(R Z5811 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1957 u104 104) u110 110),(R (R (R Z7457 u52 52) u99 99) u116 116),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z387,Z4448,Z387,Z387⟩,⟨Z1201,(R (R (R Z6586 u52 52) u99 99) u116 116),Z1201,Z1201⟩,⟨(R u37 Z2291 37),(R Z7746 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3274⟩,⟨⟨(R u108 Z610 108),(R Z4756 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1400 27),(R (R Z6874 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2548,Z3546⟩,⟨⟨Z780,(R Z5134 u56 56),Z780,Z780⟩,⟨Z1614,(R Z7086 u99 99),Z1614,Z1614⟩,(R Z2829 u56 56),Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4188,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,(R Z5998 u104 104),Z1001,Z1001⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7523 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z443 65),Z4528,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1246,(R Z6622 u104 104),Z1246,Z1246⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R (R Z7792 u52 52) u99 99) u116 116),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3305⟩,⟨⟨Z671,(R Z4858 u8 8),Z671,Z671⟩,⟨Z1447,Z6920,Z1447,Z1447⟩,(R Z2593 u116 116),Z3591⟩,⟨⟨Z812,Z5192,Z812,Z812⟩,⟨(R u94 Z1647 94),(R Z7144 u99 99),(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2889,Z3860⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4288,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z6154 u52 52) u116 116),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u108 Z2157 108),Z7559,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3195⟩,⟨⟨(R u27 Z522 27),Z4628,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1331 u10 10),Z6764,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2429,(R (R Z7844 u52 52) u116 116),Z2429,Z2429⟩,Z3375⟩,⟨⟨Z727,Z4931,Z727,Z727⟩,⟨(R u94 Z1536 94),(R Z6974 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u37 Z2714 37),Z3663⟩,⟨⟨Z828,(R Z5412 u56 56),Z828,Z828⟩,⟨(R Z1737 u38 38),(R (R Z7316 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2939 121),Z3946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25371 ok25371)
