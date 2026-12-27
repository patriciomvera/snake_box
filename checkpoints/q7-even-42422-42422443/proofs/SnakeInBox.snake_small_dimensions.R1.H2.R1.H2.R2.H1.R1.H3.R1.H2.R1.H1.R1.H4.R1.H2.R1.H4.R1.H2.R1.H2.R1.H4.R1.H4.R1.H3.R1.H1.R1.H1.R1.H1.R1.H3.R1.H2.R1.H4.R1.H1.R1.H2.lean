import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s18210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039058768003112) (lf 57349) (lf 57349)) (node (lf 1532083) (lf 127554355527716) (lf 1532083) (lf 1532083)) (lf 12839492374438441811996) (lf 141304224751809)) (node (node (lf 1155085) (lf 1144024268998164538) (lf 1155085) (lf 1155085)) (node (lf 68723570860061) (lf 1044949469739221034) (lf 68723570860061) (lf 68723570860061)) (lf 61029942616135) (lf 3522881)) (node (node (lf 51129237069837) (lf 12013633548) (lf 51129237069837) (lf 51129237069837)) (lf 140750441922748) (lf 140203773452463) (lf 3539327)) (node (node (lf 7046766629) (lf 990868890009813004) (lf 7046766629) (lf 7046766629)) (lf 22549241934) (lf 1121531563521933496) (lf 9150395794262824747036))) (node (node (node (lf 1335443) (lf 9150449846254446313516) (lf 1335443) (lf 1335443)) (node (lf 1564857) (lf 127555966140476) (lf 1564857) (lf 1564857)) (lf 139653010940062) (lf 3211529)) (node (node (lf 14026924173) (lf 1135039060378615872) (lf 14026924173) (lf 14026924173)) (node (lf 103916399665309) (lf 8560289157077627813956) (lf 103916399665309) (lf 103916399665309)) (lf 66527500755045) (lf 3178833)) (node (node (lf 87421577519247) (lf 13289021510) (lf 87421577519247) (lf 87421577519247)) (lf 1630279) (lf 1153054011731837136) (lf 8264916047727113371672)) (node (node (lf 90068884478223274941366282) (lf 8560181039900245147660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1744981) (lf 114852675792889672121417788) (lf 1135017067730141212))) (node (node (node (lf 1105927) (lf 1080987067414741036) (lf 1105927) (lf 1105927)) (node (lf 12953526453) (lf 120960238452816) (lf 12953526453) (lf 12953526453)) (lf 123709958095056) (lf 3195163)) (node (node (lf 10182981059645553131524) (lf 1144039663100477540) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 9298023808194401697964) (lf 8707908152260916215888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9150666052579048063176) (lf 3408231)) (node (node (lf 88255274378863047984037892) (lf 90169080578056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1044949476249747652) (lf 8121131061) (lf 1080987066072563736)) (node (node (lf 7315365933) (lf 107761669537806) (lf 7315365933) (lf 7315365933)) (lf 1108007568553951382) (lf 2089087) (lf 1135039057962696732))) (node (node (node (lf 1122313) (lf 1117002670428586030) (lf 1122313) (lf 1122313)) (node (lf 138001528627387) (lf 130857722298476) (lf 138001528627387) (lf 138001528627387)) (lf 107598678076773038304280612) (lf 3244337)) (node (node (lf 12349284488) (lf 1144046260975550548) (lf 12349284488) (lf 12349284488)) (lf 12953575583) (lf 16175177957) (lf 3342703)) (node (node (lf 8412526040113556504708) (lf 90169349013516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1810573) (lf 991351) (lf 6641602571436743295004)) (node (node (lf 131404458745999) (lf 8560226076996030562318) (lf 131404458745999) (lf 131404458745999)) (lf 1549304248956256280) (lf 70927023841345) (lf 9150449844055423057960)))) (node (node (node (node (lf 548869) (lf 7822203208151649861676) (lf 548869) (lf 548869)) (node (lf 93091568025198314593337380) (lf 13288128554) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1826911) (lf 141303956250817)) (node (node (lf 9887652997285959254020) (lf 1008916280579457088) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35738221912093) (lf 8560172059089269456956) (lf 35738221912093) (lf 35738221912093)) (lf 128108608643271) (lf 3227973)) (node (node (lf 6241624093) (lf 990890333708189708) (lf 6241624093) (lf 6241624093)) (lf 581699) (lf 1144046262788341934) (lf 16107765771)) (node (node (lf 92919941079177) (lf 1152998479011069964) (lf 92919941079177) (lf 92919941079177)) (lf 15101206729) (lf 8523833403) (lf 8264979100320919928860))) (node (node (node (lf 2483101701) (lf 1008916279237279788) (lf 2483101701) (lf 2483101701)) (node (lf 1564839) (lf 120959433146436) (lf 1564839) (lf 1564839)) (lf 53332690051153) (lf 3195149)) (node (node (lf 114358739894408) (lf 1035944475950366804) (lf 114358739894408) (lf 114358739894408)) (node (lf 139100906021021) (lf 8560226107782356140102) (lf 139100906021021) (lf 139100906021021)) (lf 1621353597059760168) (lf 3342673)) (node (node (lf 122608365592719) (lf 16577593424) (lf 122608365592719) (lf 122608365592719)) (lf 127008023044231) (lf 111830139851395718072385586) (lf 9150368770466037219352)) (node (node (lf 3020251173) (lf 8560226075896518934540) (lf 3020251173) (lf 3020251173)) (lf 6241820741) (lf 139105067180221) (lf 8412724189696705167388))) (node (node (node (lf 4764803079) (lf 8486529189186280128556) (lf 4764803079) (lf 4764803079)) (node (lf 12953526441) (lf 130855843250256) (lf 12953526441) (lf 12953526441)) (lf 6913040483) (lf 3522847)) (node (node (lf 10268893319) (lf 136355549610104) (lf 10268893319) (lf 10268893319)) (node (lf 9298023808193998979228) (lf 9445777921807710224476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9150666052579047833768) (lf 3309929)) (node (node (lf 125906229436579) (lf 114358336749576) (lf 125906229436579) (lf 125906229436579)) (lf 876623) (lf 7852564533) (lf 1117024659184746520)) (node (node (lf 103915460010125) (lf 122055320911886) (lf 103915460010125) (lf 103915460010125)) (lf 6510272597) (lf 141304358985967) (lf 9372080982320913285148))) (node (node (node (lf 1188972293469052932) (lf 7084387492795500675124) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1126003273486450842) (lf 8191291207615796346916) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 125909316706469) (lf 3424565)) (node (node (lf 85232590831888008332066826) (lf 9298185957018279116896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 17114325179) (lf 16175177901) (lf 3375481)) (node (node (lf 2751782919) (lf 108861046964236) (lf 2751782919) (lf 2751782919)) (lf 6376005711) (lf 2089207) (lf 7822194192156302082076)) (node (node (lf 130854635823246) (lf 107762474844186) (lf 130854635823246) (lf 130854635823246)) (lf 8255168603) (lf 70926889590881) (lf 1026930677478359080)))) (node (node (node (node (lf 548871) (lf 7822230229749414133804) (lf 548871) (lf 548871)) (node (lf 846777897163571364) (lf 15570108458) (lf 846777897163571364) (lf 846777897163571364)) (lf 69825364418591) (lf 9482770506747171569856)) (node (node (lf 9961448981879698046982) (lf 1144024269400817728) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 68723570810925) (lf 8117459212916736180292) (lf 68723570810925) (lf 68723570810925)) (lf 131407143526599) (lf 3162439)) (node (node (lf 120956816408716) (lf 12013748250) (lf 120956816408716) (lf 120956816408716)) (lf 1459221259480481796) (lf 132507192107217) (lf 900805697581842456)) (node (node (lf 128105521160357) (lf 7305793435686459179020) (lf 128105521160357) (lf 128105521160357)) (lf 1843409) (lf 139654890217658) (lf 8265006121918684200988))) (node (node (node (lf 4630618117) (lf 7896161321232462676012) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361316282518) (lf 130855037943876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70925010329681) (lf 3326221)) (node (node (lf 221203) (lf 1144031966519083094) (lf 221203) (lf 221203)) (node (lf 106115557073053) (lf 9445732873716808532038) (lf 106115557073053) (lf 106115557073053)) (lf 132506789404841) (lf 3244381)) (node (node (lf 2885984291) (lf 114361222430762) (lf 2885984291) (lf 2885984291)) (lf 126458200121478) (lf 2007219) (lf 1008916277895102488)) (node (node (lf 24741897609229) (lf 8560280119092047478796) (lf 24741897609229) (lf 24741897609229)) (lf 134155184283844) (lf 141304224653501) (lf 9371954881531346681884))) (node (node (node (lf 10134560903) (lf 1144046258291195948) (lf 10134560903) (lf 10134560903)) (node (lf 16711622825) (lf 129757136912476) (lf 16711622825) (lf 16711622825)) (lf 126459139874978) (lf 3457321)) (node (node (lf 14429642887) (lf 1144052857240010876) (lf 14429642887) (lf 14429642887)) (lf 4362592287) (lf 7449960491) (lf 3260781)) (node (node (lf 125906229469349) (lf 129751499767816) (lf 125906229469349) (lf 125906229469349)) (lf 1712325) (lf 16712114389) (lf 9372080980121890029592)) (node (node (lf 129754989961356) (lf 7674584203072756809742) (lf 129754989961356) (lf 129754989961356)) (lf 6510272537) (lf 140203773386943) (lf 131954818400286))) (node (node (node (lf 13490135177) (lf 1080969475765305396) (lf 13490135177) (lf 13490135177)) (node (lf 35738222026797) (lf 891820483057057834) (lf 35738222026797) (lf 35738222026797)) (lf 134706081079461) (lf 3424567)) (node (node (lf 86871888846994) (lf 9298276029010826690656) (lf 86871888846994) (lf 86871888846994)) (lf 1581121) (lf 1135039063399366828) (lf 3187075)) (node (node (lf 15503532199) (lf 127552744914956) (lf 15503532199) (lf 15503532199)) (lf 7449731143) (lf 113643749955258445950943288) (lf 9150359765465805717532)) (node (node (lf 4362444841) (lf 127553684439066) (lf 4362444841) (lf 4362444841)) (lf 68725987057749) (lf 141304359002361) (lf 1135017068535447592)))) (node (node (node (node (lf 1204357) (lf 9297996777246626889772) (lf 1204357) (lf 1204357)) (node (lf 466967) (lf 108864268189756) (lf 466967) (lf 466967)) (lf 140202833862815) (lf 3252619)) (node (node (lf 10671480967) (lf 9298167925027583557696) (lf 10671480967) (lf 10671480967)) (node (lf 106115557187757) (lf 8191345268403510935620) (lf 106115557187757) (lf 106115557187757)) (lf 9076843046387410583718) (lf 3162443)) (node (node (lf 120958896808076) (lf 16577429564) (lf 120958896808076) (lf 120958896808076)) (lf 125908377215173) (lf 132507057856721) (lf 1080949682676662296)) (node (node (lf 1044936279962468516) (lf 8781532961585907662860) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 16175079633) (lf 70926889361469) (lf 1026930676673052700))) (node (node (node (lf 11074084997) (lf 9298113870836938735660) (lf 11074084997) (lf 11074084997)) (node (lf 4362543145) (lf 127556637229126) (lf 4362543145) (lf 4362543145)) (lf 8657838161) (lf 3326223)) (node (node (lf 14161240211) (lf 1144037464077221984) (lf 14161240211) (lf 14161240211)) (node (lf 139100905971885) (lf 8781641085360360095824) (lf 139100905971885) (lf 139100905971885)) (lf 132506789388489) (lf 3318163)) (node (node (lf 1017911383462019235) (lf 990906279244038224) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 114912455614601) (lf 1728691) (lf 8265096191712208519192)) (node (node (lf 59926403964941) (lf 9445777877827245113356) (lf 59926403964941) (lf 59926403964941)) (lf 122609976631447) (lf 9445872513900345131228) (lf 9298185919634883772444))) (node (node (node (lf 11208351879) (lf 900825490267832366) (lf 11208351879) (lf 11208351879)) (node (lf 34638710399003) (lf 129757271130206) (lf 34638710399003) (lf 34638710399003)) (lf 59930430971973) (lf 3309867)) (node (node (lf 10268885128) (lf 1080987070099095636) (lf 10268885128) (lf 10268885128)) (lf 8523341871) (lf 68726792429613) (lf 3211631)) (node (node (lf 6641602578041397330052) (lf 78074720927756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1810629) (lf 16980549813) (lf 8412471988117571960860)) (node (node (lf 7449468943) (lf 8117450176030667472910) (lf 7449468943) (lf 7449468943)) (lf 8120868889) (lf 9445881518900173848766) (lf 9298275992726942973982))) (node (node (node (lf 106507) (lf 1144024268595511348) (lf 106507) (lf 106507)) (node (lf 33539064504349) (lf 1044943972181000234) (lf 33539064504349) (lf 33539064504349)) (lf 8707908163813707907236) (lf 3350935)) (node (node (lf 1286173) (lf 1117024664285020260) (lf 1286173) (lf 1286173)) (lf 141300197728441) (lf 13503584176538449985582) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 7674584201973245181964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7449731087) (lf 141303956185273) (lf 7084360458003596869660)) (node (node (lf 167130062749736) (lf 11006197796) (lf 167130062749736) (lf 167130062749736)) (lf 12839492374438441861204) (lf 141304358969585) (lf 9298167911833444024360))))) (node (node (node (node (node (lf 90117) (lf 1144046258022760488) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 129753378816036) (lf 1466531) (lf 1466531)) (lf 139103322218709) (lf 141304224686305)) (node (node (lf 1206980094170578948) (lf 1135039059975962682) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35738221977645) (lf 1071971067906097194) (lf 35738221977645) (lf 35738221977645)) (lf 108203214782563847118798886) (lf 3547567)) (node (node (lf 51131384569883) (lf 9396215820) (lf 51131384569883) (lf 51131384569883)) (lf 140750441922744) (lf 139654084813030) (lf 1144000075715338268)) (node (node (lf 57727112224777) (lf 999876089398771724) (lf 57727112224777) (lf 57727112224777)) (lf 184724396580942) (lf 1153058410315186360) (lf 9297969746852769595420))) (node (node (node (lf 89070240841860) (lf 9298023798844391161900) (lf 89070240841860) (lf 89070240841860)) (node (lf 1515687) (lf 140750105870396) (lf 1515687) (lf 1515687)) (lf 139652943757470) (lf 3227913)) (node (node (lf 14026924169) (lf 9298276011418640646208) (lf 14026924169) (lf 14026924169)) (node (lf 139100906021045) (lf 8781650085962545086532) (lf 139100906021045) (lf 139100906021045)) (lf 57731273498665) (lf 3211601)) (node (node (lf 105014032031887) (lf 13959299123) (lf 105014032031887) (lf 105014032031887)) (lf 12027664488512300269574) (lf 1153054011731804368) (lf 9150359763266782461976)) (node (node (lf 90068884532267570048622602) (lf 9445624755439914237964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 6241820741) (lf 114852675792886373586534460) (lf 1144024266984898588))) (node (node (node (lf 1006706695) (lf 9150593961442522431532) (lf 1006706695) (lf 1006706695)) (node (lf 12416622761) (lf 122059750096976) (lf 12416622761) (lf 12416622761)) (lf 140752589668572) (lf 3277083)) (node (node (lf 2080579607) (lf 131956832010342) (lf 2080579607) (lf 2080579607)) (node (lf 9298023808194401697948) (lf 9445777915210640457808) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9150666052579048063144) (lf 3457383)) (node (node (lf 95119098552483) (lf 9127149576) (lf 95119098552483) (lf 95119098552483)) (lf 8560226109437932765320) (lf 8389566565) (lf 9150593950447406153752)) (node (node (lf 7315234829) (lf 108861181181966) (lf 7315234829) (lf 7315234829)) (lf 1108003719927611542) (lf 115457138711704186634616894) (lf 1144046257217454108))) (node (node (node (lf 1188963496369373188) (lf 1144024268192858158) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 138001394393243) (lf 936838887815594020) (lf 138001394393243) (lf 138001394393243)) (lf 107598678058756990325784612) (lf 3309873)) (node (node (lf 1269787) (lf 1080987070233313366) (lf 1269787) (lf 1269787)) (lf 17114341567) (lf 132507057823917) (lf 3482023)) (node (node (lf 8412526040113757855876) (lf 9395585036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1941645) (lf 1040503) (lf 6862963500321660567580)) (node (node (lf 104465350049934) (lf 8781587005880947834894) (lf 104465350049934) (lf 104465350049934)) (lf 6376104027) (lf 70927023808609) (lf 9371810772940340330536)))) (node (node (node (node (lf 90119) (lf 1080959579623637036) (lf 90119) (lf 90119)) (node (lf 103916265447589) (lf 13959299114) (lf 103916265447589) (lf 103916265447589)) (lf 69825498701911) (lf 141303419248833)) (node (node (lf 11611119757) (lf 131954818678848) (lf 11611119757) (lf 11611119757)) (node (lf 68723839311917) (lf 8117459208518689669180) (lf 68723839311917) (lf 68723839311917)) (lf 131407277777095) (lf 3260741)) (node (node (lf 51131384569869) (lf 990868891822161932) (lf 51131384569869) (lf 51131384569869)) (lf 1613893) (lf 139654017630382) (lf 131956428505099)) (node (node (lf 128104447402149) (lf 7231970430594467725324) (lf 128104447402149) (lf 128104447402149)) (lf 16174948553) (lf 17114833147) (lf 1080966175619760156))) (node (node (node (lf 4630585349) (lf 131954818514988) (lf 4630585349) (lf 4630585349)) (node (lf 1564823) (lf 122058944790596) (lf 1564823) (lf 1564823)) (lf 70925010329693) (lf 3244301)) (node (node (lf 13959807116) (lf 131955624050772) (lf 13959807116) (lf 13959807116)) (node (lf 106115557138605) (lf 9445669823322025230406) (lf 106115557138605) (lf 106115557138605)) (lf 1621361843598295080) (lf 3211609)) (node (node (lf 855771350710796430) (lf 14764703795) (lf 855771350710796430) (lf 855771350710796430)) (lf 117661167575174) (lf 2056437) (lf 9297942723055982067736)) (node (node (lf 4094009387) (lf 8707800028486463782924) (lf 4094009387) (lf 4094009387)) (lf 1098999269653364932) (lf 141304224719085) (lf 1080987066340999196))) (node (node (node (lf 1543626759) (lf 9150611975841031946284) (lf 1543626759) (lf 1543626759)) (node (lf 12953526425) (lf 140751448047696) (lf 12953526425) (lf 12953526425)) (lf 15504023779) (lf 3227941)) (node (node (lf 14429659287) (lf 138554572865660) (lf 14429659287) (lf 14429659287)) (lf 1564735) (lf 9150666052578913616040) (lf 3178861)) (node (node (lf 99517413531813) (lf 120955406614536) (lf 99517413531813) (lf 99517413531813)) (lf 647179) (lf 7852433461) (lf 1135039057694261272)) (node (node (lf 130304812884133) (lf 127552879132686) (lf 130304812884133) (lf 130304812884133)) (lf 8120885333) (lf 141304358887647) (lf 7895981169550786134046))) (node (node (node (lf 92919001325703) (lf 900822192135553076) (lf 92919001325703) (lf 92919001325703)) (node (lf 1126004372998078618) (lf 8707800041680603316260) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 130307766132901) (lf 3473717)) (node (node (lf 85232590957989897477251082) (lf 1117024664016584800) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12819226783) (lf 16980484325) (lf 3408249)) (node (node (lf 6912548903) (lf 114358605185036) (lf 6912548903) (lf 6912548903)) (lf 7449747535) (lf 2023655) (lf 7895981168451274506268)) (node (node (lf 3154485289) (lf 108861986488346) (lf 3154485289) (lf 3154485289)) (lf 1810525) (lf 70926889590849) (lf 1035937876733116456)))) (node (node (node (node (lf 548899) (lf 1080962878158569516) (lf 548899) (lf 548899)) (node (lf 9002857885867424759972) (lf 15838576682) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 105784551419033653416149022) (lf 9482770506746634698944)) (node (node (lf 9961593105863866925062) (lf 1080980471687053376) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 68723570810909) (lf 8191246189211708604484) (lf 68723570810909) (lf 68723570810909)) (lf 131407143526567) (lf 3211591)) (node (node (lf 120958896808090) (lf 11006271524) (lf 120958896808090) (lf 120958896808090)) (lf 11953940565910645915652) (lf 141303419363561) (lf 7822122132363240767512)) (node (node (lf 128104447385737) (lf 8117450174931155845132) (lf 128104447385737) (lf 128104447385737)) (lf 1974481) (lf 2072701) (lf 1080969474154692636))) (node (node (node (lf 565253) (lf 8265096202707324796972) (lf 565253) (lf 565253)) (node (lf 1515577) (lf 140750642741316) (lf 1515577) (lf 1515577)) (lf 6510321745) (lf 3162383)) (node (node (lf 1812127763) (lf 131956429357152) (lf 1812127763) (lf 1812127763)) (node (lf 139101174472877) (lf 9445777909713082318918) (lf 139101174472877) (lf 139101174472877)) (lf 136904835915945) (lf 3277149)) (node (node (lf 2886000675) (lf 936856486645727300) (lf 2886000675) (lf 2886000675)) (lf 128106595147973) (lf 2056419) (lf 131954818351128)) (node (node (lf 59926403964965) (lf 8781641047976964751372) (lf 59926403964965) (lf 59926403964965)) (lf 1761367) (lf 141304224522429) (lf 8486529180390187106332))) (node (node (node (lf 11208302727) (lf 9298276000423524368428) (lf 11208302727) (lf 11208302727)) (node (lf 16711622809) (lf 130856648556636) (lf 16711622809) (lf 16711622809)) (lf 1876069) (lf 3522857)) (node (node (lf 7895918115861830975622) (lf 8265105231896812109908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8523358271) (lf 8255266859) (lf 3309933)) (node (node (lf 125905424130181) (lf 130851011411976) (lf 125905424130181) (lf 125905424130181)) (lf 1810641) (lf 16712114357) (lf 6420223628153316507676)) (node (node (lf 1433647) (lf 882783596853936142) (lf 1433647) (lf 1433647)) (lf 8120885273) (lf 9445881521099734106334) (lf 1144024267119116318))) (node (node (node (lf 13490266249) (lf 9298023803242437673012) (lf 13490266249) (lf 13490266249)) (node (lf 35738222026781) (lf 990899676335603754) (lf 35738222026781) (lf 35738222026781)) (lf 130307497435301) (lf 3473719)) (node (node (lf 102265185861787) (lf 9372063005305799114848) (lf 102265185861787) (lf 102265185861787)) (lf 8657575999) (lf 1957999) (lf 3219847)) (node (node (lf 15503515811) (lf 129751768203276) (lf 15503515811) (lf 15503515811)) (lf 5302181903) (lf 141303956283625) (lf 9297933718055750565916)) (node (node (lf 1369129474180087848) (lf 129752707727386) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 53332555767837) (lf 141304359002353) (lf 1144024267790204968)))) (node (node (node (node (lf 1335429) (lf 900825490133614636) (lf 1335429) (lf 1335429)) (node (lf 516119) (lf 114361826410556) (lf 516119) (lf 516119)) (lf 140202699579551) (lf 3318163)) (node (node (lf 11745353871) (lf 9371954901322555981888) (lf 11745353871) (lf 11745353871)) (node (lf 106115557187741) (lf 8560280149878373056580) (lf 106115557187741) (lf 106115557187741)) (lf 9076870068535266164902) (lf 3195211)) (node (node (lf 1302559) (lf 13153894451) (lf 1302559) (lf 1302559)) (lf 15369674949) (lf 141303419347153) (lf 900814493674995736)) (node (node (lf 1044928033423917192) (lf 7674737324360576057356) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14430150867) (lf 68726792364093) (lf 1035937875927810076))) (node (node (node (lf 13221568645) (lf 8265105209906579554348) (lf 13221568645) (lf 13221568645)) (node (lf 8120705081) (lf 129755660517446) (lf 8120705081) (lf 8120705081)) (lf 141302345490653) (lf 3227925)) (node (node (lf 945853788618670227) (lf 1035953272043389028) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139100905971869) (lf 9445723872015111913552) (lf 139100905971869) (lf 139100905971869)) (lf 132506789388457) (lf 3391845)) (node (node (lf 1351717) (lf 76974940848136) (lf 1351717) (lf 1351717)) (lf 128106595147913) (lf 9224480056518695862450) (lf 9150539907251877609496)) (node (node (lf 3020201997) (lf 8781713105571002810380) (lf 3020201997) (lf 3020201997)) (lf 118211661586583) (lf 9445872513900345000124) (lf 1080990364875931676))) (node (node (node (lf 13355835527) (lf 954873083842953262) (lf 13355835527) (lf 13355835527)) (node (lf 33539064422427) (lf 130856782774366) (lf 33539064422427) (lf 33539064422427)) (lf 59930430971941) (lf 3522863)) (node (node (lf 12349284502) (lf 9150593983432754987092) (lf 12349284502) (lf 12349284502)) (lf 8523341855) (lf 1639370194860933164) (lf 3244399)) (node (node (lf 8412526040113757855906) (lf 8117206980551277395980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1941701) (lf 16443547829) (lf 8486258964412544385052)) (node (node (lf 61026049810447) (lf 8781532962685419290638) (lf 61026049810447) (lf 61026049810447)) (lf 8120967193) (lf 2105473) (lf 8412490009113151242280))) (node (node (node (lf 122891) (lf 9298023806540972556346) (lf 122891) (lf 122891)) (node (lf 68723570860085) (lf 1153030364848504874) (lf 68723570860085) (lf 68723570860085)) (lf 9003074083391570215076) (lf 3375425)) (node (node (lf 1946378253) (lf 1117024664419237990) (lf 1946378253) (lf 1946378253)) (lf 106115624304824) (lf 140203907735783) (lf 3539325)) (node (node (lf 1384489) (lf 882782497342308364) (lf 1384489) (lf 1384489)) (lf 1712209) (lf 1153058410315284712) (lf 900818891990007836)) (node (node (lf 434227) (lf 107763145932836) (lf 434227) (lf 434227)) (lf 12839366271999406669852) (lf 141304358969537) (lf 1080989266169593896))))) (node (node (node (node (node (lf 155653) (lf 9298275998224501112872) (lf 155653) (lf 155653)) (node (lf 1466515) (lf 130852890460196) (lf 1466515) (lf 1466515)) (lf 139103053717661) (lf 141304224686273)) (node (node (lf 1206988890263601156) (lf 1144046259230720058) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35738221977629) (lf 999920069864292394) (lf 35738221977629) (lf 35738221977629)) (lf 108203214755541699262988326) (lf 3178821)) (node (node (lf 4093878285) (lf 936847138179645452) (lf 4093878285) (lf 4093878285)) (lf 140750441906360) (lf 131957436235950) (lf 123158724870155)) (node (node (lf 7046766601) (lf 1062926485121482764) (lf 7046766601) (lf 7046766601)) (lf 184724396580942) (lf 2056315) (lf 7084387479601361141788))) (node (node (node (lf 872488965) (lf 9371810775139363586092) (lf 872488965) (lf 872488965)) (node (lf 1515671) (lf 108864805060676) (lf 1515671) (lf 1515671)) (lf 1843297) (lf 3326217)) (node (node (lf 14026907785) (lf 9372062987713613070400) (lf 14026907785) (lf 14026907785)) (node (lf 103916399599773) (lf 9445777908613570691140) (lf 103916399599773) (lf 103916399599773)) (lf 66527500754985) (lf 3244369)) (node (node (lf 122606218076303) (lf 13960110160) (lf 122606218076303) (lf 122606218076303)) (lf 12027736546106338197510) (lf 1153054011597586640) (lf 9297933715856727310360)) (node (node (lf 90068884532266470469812234) (lf 8117504218126684389388) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 761941) (lf 141304224768237) (lf 8412670146501176623132))) (node (node (node (lf 1543577607) (lf 9298167914032467279916) (lf 1543577607) (lf 1543577607)) (node (lf 12416622745) (lf 127557308317776) (lf 12416622745) (lf 12416622745)) (lf 1153045214564942032) (lf 3408159)) (node (node (lf 10268893331) (lf 1117019164847833190) (lf 10268893331) (lf 10268893331)) (node (lf 9298023808194401632412) (lf 8781650099156684619868) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8855486620552901755048) (lf 3211625)) (node (node (lf 125905424130211) (lf 103363220307976) (lf 125905424130211) (lf 125905424130211)) (lf 1044949476249747592) (lf 8389566549) (lf 9298167903037351002136)) (node (node (lf 59926403915789) (lf 114358739402766) (lf 59926403915789) (lf 59926403915789)) (lf 1108007568553853078) (lf 115457138711704186097745982) (lf 9298275991627431346204))) (node (node (node (lf 1188972292462395396) (lf 1080980470479093806) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 855787295844221082) (lf 1062939679261016100) (lf 855787295844221082) (lf 855787295844221082)) (lf 128108474425509) (lf 3375413)) (node (node (lf 32437673631771) (lf 9150593984532266614870) (lf 32437673631771) (lf 32437673631771)) (lf 12819325103) (lf 16980517101) (lf 3359091)) (node (node (lf 2751782947) (lf 103363488743436) (lf 2751782947) (lf 2751782947)) (lf 1062970472298741900) (lf 974951) (lf 7084324429206577840156)) (node (node (lf 130854635823270) (lf 10335109146) (lf 130854635823270) (lf 130854635823270)) (lf 6241869851) (lf 70927023808577) (lf 954873083440300072)))) (node (node (node (node (lf 155655) (lf 6862999537914772619308) (lf 155655) (lf 155655)) (node (lf 134702591025317) (lf 14764703786) (lf 134702591025317) (lf 134702591025317)) (lf 53332690001951) (lf 9482770506747171700960)) (node (node (lf 1417357) (lf 1117002671636545600) (lf 1417357) (lf 1417357)) (node (lf 68723839311901) (lf 8560181066288524214332) (lf 68723839311901) (lf 68723839311901)) (lf 131407277777063) (lf 3293509)) (node (node (lf 103914386186381) (lf 999897532962947084) (lf 103914386186381) (lf 103914386186381)) (lf 1459221260487139394) (lf 132507192107241) (lf 131956428505155)) (node (node (lf 128104447402121) (lf 7305757406889440149516) (lf 128104447402121) (lf 128104447402121)) (lf 1712329) (lf 16980598971) (lf 9297996768450533867548))) (node (node (node (lf 106501) (lf 1117002670294368300) (lf 106501) (lf 106501)) (node (lf 1368215) (lf 127556503011396) (lf 1368215) (lf 1368215)) (lf 6510338129) (lf 3260685)) (node (node (lf 13959807112) (lf 1117009269243183188) (lf 13959807112) (lf 13959807112)) (node (lf 106115557138589) (lf 8560280150977884684358) (lf 106115557138589) (lf 106115557138589)) (lf 132506789404901) (lf 3227993)) (node (node (lf 999903581552459926) (lf 14765416540) (lf 999903581552459926) (lf 999903581552459926)) (lf 126457260597382) (lf 2007267) (lf 1080969473886257176)) (node (node (lf 3020251149) (lf 9445669791436188024844) (lf 3020251149) (lf 3020251149)) (lf 120960574963908) (lf 141304224719037) (lf 9150593952646429409308))) (node (node (node (lf 4764852231) (lf 1117024660526923820) (lf 4764852231) (lf 4764852231)) (node (lf 16711688377) (lf 122060555403356) (lf 16711688377) (lf 16711688377)) (lf 15369789603) (lf 3309861)) (node (node (lf 14429642899) (lf 139654084493438) (lf 14429642899) (lf 14429642899)) (lf 4362592315) (lf 7449976939) (lf 3195245)) (node (node (lf 95119098552453) (lf 122054918258696) (lf 95119098552453) (lf 95119098552453)) (lf 876635) (lf 16980582645) (lf 9298275989428408090648)) (node (node (lf 130303739076749) (lf 129751902421006) (lf 130303739076749) (lf 130303739076749)) (lf 5839167513) (lf 141304358887615) (lf 8264916051025648255006))) (node (node (node (lf 92919001325701) (lf 9297996781644673400884) (lf 92919001325701) (lf 92919001325701)) (node (lf 1548349) (lf 882808885621522474) (lf 1548349) (lf 1548349)) (lf 134705812644005) (lf 3522869)) (node (node (lf 85232590957988797898440714) (lf 1135039062526099552) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 17114325167) (lf 15906676909) (lf 3449251)) (node (node (lf 6912598055) (lf 120955675049996) (lf 6912598055) (lf 6912598055)) (lf 5436465167) (lf 2023639) (lf 8264916049926136627228)) (node (node (lf 4362461229) (lf 114359544709146) (lf 4362461229) (lf 4362461229)) (lf 68725987057755) (lf 70926889394241) (lf 131954818482216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297969755648862617644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098981675520925874) (lf 15972810794) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 140202833862871) (lf 9482761497348356702400)) (node (node (lf 9961593105864873598986) (lf 1080987068756918336) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 68723570745373) (lf 8560181070686570725444) (lf 68723570745373) (lf 68723570745373)) (lf 131407143297191) (lf 3227975)) (node (node (lf 990895282651873420) (lf 11006828580) (lf 990895282651873420) (lf 990895282651873420)) (lf 14295834821) (lf 132507192074449) (lf 7895909108658213191704)) (node (node (lf 128105521160329) (lf 8191237151226128269324) (lf 128105521160329) (lf 128105521160329)) (lf 15101206729) (lf 68727732019261) (lf 9150449837458353291292))) (node (node (node (lf 4630814725) (lf 1080980470344876076) (lf 4630814725) (lf 4630814725)) (node (lf 4362543157) (lf 114362497499206) (lf 4362543157) (lf 4362543157)) (lf 8657838173) (lf 3211535)) (node (node (lf 10403111059) (lf 1117015866312949856) (lf 10403111059) (lf 10403111059)) (node (lf 139101174472861) (lf 8191345275000580702288) (lf 139101174472861) (lf 139101174472861)) (lf 128108608430249) (lf 3342685)) (node (node (lf 11208532131) (lf 990899682174271556) (lf 11208532131) (lf 11208532131)) (lf 110514274869385) (lf 2056403) (lf 1144024266716463128)) (node (node (lf 33538124898317) (lf 9445723834631716569100) (lf 33538124898317) (lf 33538124898317)) (lf 6376054855) (lf 139104664527037) (lf 1080989265364287516))) (node (node (node (lf 13355786375) (lf 9372062976718496792620) (lf 13355786375) (lf 13355786375)) (node (lf 9150449853405299277976) (lf 140752253354076) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 59930430972003) (lf 3162411)) (node (node (lf 1253401) (lf 9150548947436481200212) (lf 1253401) (lf 1253401)) (lf 4228341791) (lf 1941613) (lf 3342701)) (node (node (lf 125906229502117) (lf 140746616209416) (lf 125906229502117) (lf 125906229502117)) (lf 1941713) (lf 16980549861) (lf 900812294920142876)) (node (node (lf 3154468879) (lf 936826793187688462) (lf 3154468879) (lf 3154468879)) (lf 8120967253) (lf 9445881521099734106302) (lf 1135039058096914462))) (node (node (node (lf 110512261243017) (lf 131954818580532) (lf 110512261243017) (lf 110512261243017)) (node (lf 68723839311931) (lf 999906875724562474) (lf 68723839311931) (lf 68723839311931)) (lf 134705543946405) (lf 3359035)) (node (node (lf 102265051635858) (lf 9372081019704308629600) (lf 102265051635858) (lf 102265051635858)) (lf 8657575997) (lf 69826438291503) (lf 3375485)) (node (node (lf 15503581351) (lf 130851279847436) (lf 15503581351) (lf 15503581351)) (lf 7449862223) (lf 141303956283577) (lf 8264925057125391384604)) (node (node (lf 167128854790184) (lf 130852219371546) (lf 167128854790184) (lf 167128854790184)) (lf 68725987057693) (lf 141304359002337) (lf 1080980470076440616)))) (node (node (node (node (lf 1204359) (lf 8265006130714777223212) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123072213014) (lf 120958896275516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 139653010940118) (lf 3547567)) (node (node (lf 95668115988614) (lf 1080989267780206656) (lf 95668115988614) (lf 95668115988614)) (node (lf 139101174472891) (lf 8781641078763290329156) (lf 139101174472891) (lf 139101174472891)) (lf 9076870067985174806694) (lf 3244363)) (node (node (lf 10551960982613777399822) (lf 13154803780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 15369543813) (lf 141303419314385) (lf 7822194189957278826520)) (node (node (lf 1044936279962468488) (lf 8117459182130410602508) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14430134419) (lf 114852675792889672658419772) (lf 131954818383900))) (node (node (node (lf 11074117765) (lf 9150548925446248644652) (lf 11074117765) (lf 11074117765)) (node (lf 3825541145) (lf 130855172161606) (lf 3825541145) (lf 3825541145)) (lf 141302345490641) (lf 3277077)) (node (node (lf 5704687641) (lf 131956697792612) (lf 5704687641) (lf 5704687641)) (node (lf 139100905906333) (lf 8560289163674697580624) (lf 139100905906333) (lf 139100905906333)) (lf 136904835899561) (lf 3457381)) (node (node (lf 29140078370853) (lf 78074452492296) (lf 29140078370853) (lf 29140078370853)) (lf 128106595131529) (lf 8389599349) (lf 8265105198911463276568)) (node (node (lf 7315234853) (lf 84671925010446) (lf 7315234853) (lf 7315234853)) (lf 122609976533143) (lf 9445872513899808129212) (lf 9150620974244193681436))) (node (node (node (lf 13355901063) (lf 1008916279371497518) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550665770) (lf 129757942218856) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 57731139018789) (lf 3178801)) (node (node (lf 101165338640520) (lf 9298185950421209350228) (lf 101165338640520) (lf 101165338640520)) (lf 12953575611) (lf 1639378441399517228) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 8190993956846249820172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1613965) (lf 16443416757) (lf 1080956280014962716)) (node (node (lf 91277957943849737030778894) (lf 8191246159524894654478) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1549304248956272724) (lf 70927023841401) (lf 8265006128515753967656))) (node (node (node (lf 221195) (lf 131954818629690) (lf 221195) (lf 221195)) (node (lf 33539064438813) (lf 990906273405468714) (lf 33539064438813) (lf 33539064438813)) (lf 9003074085041038983332) (lf 3408193)) (node (node (lf 6241361947) (lf 1135043461646352504) (lf 6241361947) (lf 6241361947)) (lf 1153027620231151800) (lf 132507192058031) (lf 3359103)) (node (node (lf 2751782921) (lf 891789696731267084) (lf 2751782921) (lf 2751782921)) (lf 184724396580942) (lf 9445854497302812360888) (lf 8264952078723155656732)) (node (node (lf 483379) (lf 114360215797796) (lf 483379) (lf 483379)) (lf 12839492374438441861148) (lf 141304358904001) (lf 1080990365681238056))))) (node (node (node (node (node (lf 286725) (lf 9372080988917983051816) (lf 286725) (lf 286725)) (node (lf 1482805) (lf 13153894442) (lf 1482805) (lf 1482805)) (lf 16980353181) (lf 141303956250849)) (node (node (lf 1206988891270258698) (lf 9298276008120105762874) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 68723839311925) (lf 7305793462074738245692) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777123) (lf 3195205)) (node (node (lf 6241361933) (lf 990868890009886732) (lf 6241361933) (lf 6241361933)) (lf 565315) (lf 139654084812974) (lf 123158724870211)) (node (node (lf 89464347826474012186542088) (lf 1071933684510441484) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 22549364817) (lf 8389615675) (lf 900822190524940316))) (node (node (node (lf 73733) (lf 963880282963492908) (lf 73733) (lf 73733)) (node (lf 1466519) (lf 114362363281476) (lf 1466519) (lf 1466519)) (lf 6510338141) (lf 3178765)) (node (node (lf 9530605704) (lf 9372081002112122585152) (lf 9530605704) (lf 9530605704)) (node (lf 139100906021037) (lf 8117504250012521594950) (lf 139100906021037) (lf 139100906021037)) (lf 66527500738601) (lf 3293521)) (node (node (lf 122606218043535) (lf 13959618640) (lf 122606218043535) (lf 122606218043535)) (lf 127008023060679) (lf 1007733) (lf 8264925054926368129048)) (node (node (lf 1417261) (lf 8191291194421656813580) (lf 1417261) (lf 1417261)) (lf 696389) (lf 141304224768189) (lf 8265105201110486532124))) (node (node (node (lf 2617319431) (lf 9371954890327439704108) (lf 2617319431) (lf 2617319431)) (node (lf 16711622837) (lf 129756331606096) (lf 16711622837) (lf 16711622837)) (lf 140752589652176) (lf 3440927)) (node (node (lf 10671562903) (lf 1144040762612105318) (lf 10671562903) (lf 10671562903)) (node (lf 9298010295745849426076) (lf 9445732885811436437596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9150634525732254580904) (lf 3228009)) (node (node (lf 125905692565667) (lf 107761266884616) (lf 125905692565667) (lf 125905692565667)) (lf 745551) (lf 8389566517) (lf 9371954879332323426328)) (node (node (lf 59927477723149) (lf 120955809267726) (lf 59927477723149) (lf 59927477723149)) (lf 9076798001593970114710) (lf 115457138711701987074490430) (lf 9372062967922403770396))) (node (node (node (lf 9740061028098481635332) (lf 9298113871936450363438) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1126004373065261234) (lf 8117450188125295378468) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 130307497681061) (lf 3391797)) (node (node (lf 50031738724379) (lf 1080989269927690336) (lf 50031738724379) (lf 50031738724379)) (lf 12819325087) (lf 139104396091565) (lf 3252619)) (node (node (lf 3154452519) (lf 107761535320076) (lf 3154452519) (lf 3154452519)) (lf 5436465223) (lf 2040055) (lf 900814493943431196)) (node (node (lf 130853629116558) (lf 103364428267546) (lf 130853629116558) (lf 130853629116558)) (lf 6376087635) (lf 70927023611969) (lf 1008916278968844328)))) (node (node (node (node (lf 286727) (lf 7084360466799689891884) (lf 286727) (lf 286727)) (node (lf 134702859460773) (lf 14898937898) (lf 134702859460773) (lf 134702859460773)) (lf 69825498701855) (lf 9482770506747171700928)) (node (node (lf 1171471) (lf 1135017070146060352) (lf 1171471) (lf 1171471)) (node (lf 33538661785629) (lf 8560280145480326545468) (lf 33538661785629) (lf 33538661785629)) (lf 128108608413863) (lf 3342661)) (node (node (lf 121506572230797) (lf 12013649934) (lf 121506572230797) (lf 121506572230797)) (lf 1459212463387459588) (lf 141303419363565) (lf 6346382606463792283672)) (node (node (lf 101716168319113) (lf 8560136003903971360780) (lf 101716168319113) (lf 101716168319113)) (lf 16175079633) (lf 17114816699) (lf 900825489059872796))) (node (node (node (lf 2483134469) (lf 1144024268058640428) (lf 2483134469) (lf 2483134469)) (node (lf 2023575) (lf 129755526299716) (lf 2023575) (lf 2023575)) (lf 8657838175) (lf 3293453)) (node (node (lf 13959790728) (lf 1144030867007455316) (lf 13959790728) (lf 13959790728)) (node (lf 139101174472885) (lf 8560289158177139441734) (lf 139101174472885) (lf 139101174472885)) (lf 128108608659625) (lf 3195229)) (node (node (lf 1335331) (lf 14764925020) (lf 1335331) (lf 1335331)) (lf 1035945575462789254) (lf 2007251) (lf 954873082366558232)) (node (node (lf 7315234859) (lf 8191345237617185357836) (lf 7315234859) (lf 7315234859)) (lf 134155184283858) (lf 141304224653533) (lf 9298167905236374257692))) (node (node (node (lf 9597689991) (lf 1135039059036438572) (lf 9597689991) (lf 9597689991)) (node (lf 12416524441) (lf 127558113624156) (lf 12416524441) (lf 12416524441)) (lf 15504007331) (lf 3326245)) (node (node (lf 14429708439) (lf 1144050658216755320) (lf 14429708439) (lf 14429708439)) (lf 4362592303) (lf 7315742763) (lf 3244397)) (node (node (lf 125905692598437) (lf 127552476479496) (lf 125905692598437) (lf 125905692598437)) (lf 12175328519692063621130) (lf 16712114405) (lf 9372062965723380514840)) (node (node (lf 129753983254668) (lf 130851414065166) (lf 129753983254668) (lf 129753983254668)) (lf 8120967255) (lf 140204578824415) (lf 9371720695450234617886))) (node (node (node (lf 11342651529) (lf 900825490670485556) (lf 11342651529) (lf 11342651529)) (node (lf 35738222026805) (lf 891816085010481194) (lf 35738222026805) (lf 35738222026805)) (lf 128108474179749) (lf 3359031)) (node (node (lf 102815008792731) (lf 1144046261780856928) (lf 102815008792731) (lf 102815008792731)) (lf 17114325151) (lf 16980484269) (lf 3539321)) (node (node (lf 11745435815) (lf 122055186694156) (lf 11745435815) (lf 11745435815)) (lf 6375989319) (lf 2039929) (lf 1080958479038251036)) (node (node (lf 4362461225) (lf 120956614574106) (lf 4362461225) (lf 4362461225)) (lf 68725718605853) (lf 70926620958785) (lf 1117002670025932840)))) (node (node (node (node (lf 1106053) (lf 7084387488397454164012) (lf 1106053) (lf 1106053)) (node (lf 1098979476296319140) (lf 107764756545596) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123710025162911) (lf 3162371)) (node (node (lf 81605370723245044522893318) (lf 9150593972437638709312) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106115557187765) (lf 9445624786226239815748) (lf 106115557187765) (lf 106115557187765)) (lf 9076870068535266394278) (lf 3342663)) (node (node (lf 990895282651873420) (lf 1466410) (lf 990895282651873420) (lf 990895282651873420)) (lf 15369576645) (lf 141303419363537) (lf 8264843990133075312664)) (node (node (lf 828755251310133384) (lf 8707745985290935238668) (lf 828755251310133384) (lf 828755251310133384)) (lf 16174948553) (lf 70926889492573) (lf 9298023790048298139676))) (node (node (node (lf 9463472261) (lf 9150539918246993887276) (lf 9463472261) (lf 9463472261)) (node (lf 8120639541) (lf 120959567364166) (lf 8120639541) (lf 8120639541)) (lf 70925010313297) (lf 3244303)) (node (node (lf 14161207443) (lf 1135030264822464608) (lf 14161207443) (lf 14161207443)) (node (lf 103915996946589) (lf 8560280156475442823248) (lf 103915996946589) (lf 103915996946589)) (lf 136905372803301) (lf 3162463)) (node (node (lf 15235063971) (lf 936857586157355078) (lf 15235063971) (lf 15235063971)) (lf 128107132035271) (lf 1859795) (lf 7896161310237346398232)) (node (node (lf 59927477723179) (lf 8781650055176219508748) (lf 59927477723179) (lf 59927477723179)) (lf 122609976631495) (lf 139104127525053) (lf 9150611967044938924060))) (node (node (node (lf 10134610055) (lf 9372080991117006307372) (lf 10134610055) (lf 10134610055)) (node (lf 1531963) (lf 127558247841886) (lf 1531963) (lf 1531963)) (lf 64328745951333) (lf 3195179)) (node (node (lf 204809) (lf 8412724220483030745172) (lf 204809) (lf 204809)) (lf 8523341883) (lf 68726792478821) (lf 3162479)) (node (node (lf 125906229436549) (lf 7305757404690416893960) (lf 125906229436549) (lf 125906229436549)) (lf 1712269) (lf 16980549845) (lf 8264898035527627112476)) (node (node (lf 7449468971) (lf 7305793436785970806798) (lf 7449468971) (lf 7449468971)) (lf 6510256153) (lf 9445881521099733975230) (lf 1144046257351671838))) (node (node (node (lf 7379454317793297612932) (lf 1135017069340753972) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33539064504365) (lf 1071964470836232234) (lf 33539064504365) (lf 33539064504365)) (lf 9003074085041039229092) (lf 3391803)) (node (node (lf 102265185853586) (lf 1080990369707769956) (lf 102265185853586) (lf 102265185853586)) (lf 11806492703664705601592) (lf 13503516619794991923246) (lf 3391869)) (node (node (lf 15503515783) (lf 140746884644876) (lf 15503515783) (lf 15503515783)) (lf 6375989263) (lf 136905641238713) (lf 6862999529118679597084)) (node (node (lf 167130062766124) (lf 8781641055673546145818) (lf 167130062766124) (lf 167130062766124)) (lf 68725718556701) (lf 141304359002305) (lf 1080987067146305576)))) (node (node (node (node (lf 1335431) (lf 1080969475228434476) (lf 1335431) (lf 1335431)) (node (lf 1515699) (lf 122058407919676) (lf 1515699) (lf 1515699)) (lf 123160269340830) (lf 3383707)) (node (node (lf 9597722761) (lf 1117024661869101120) (lf 9597722761) (lf 9597722761)) (node (lf 103916399665325) (lf 9445723865418042146884) (lf 103916399665325) (lf 103916399665325)) (lf 1908841) (lf 3293515)) (node (node (lf 10551960982613777367054) (lf 13154312260) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1026937276696404100) (lf 1153054011731837160) (lf 7895981166252251250712)) (node (node (lf 1044936279962452104) (lf 8191246158425383026700) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 117661972979858) (lf 114852675792889672658288700) (lf 1117002669220626460))) (node (node (node (lf 13221798021) (lf 9371909854331165917228) (lf 13221798021) (lf 13221798021)) (node (lf 8120639529) (lf 140750776959046) (lf 8120639529) (lf 8120639529)) (lf 1153045214564942032) (lf 3162395)) (node (node (lf 10182981046451145162756) (lf 1117018065336205412) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 7084401006900703232156) (lf 9445732879214366670928) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136905372803273) (lf 3359079)) (node (node (lf 55528894308389) (lf 84671522357256) (lf 55528894308389) (lf 55528894308389)) (lf 128107132035209) (lf 8121131109) (lf 9150548914451132366872)) (node (node (lf 4094009357) (lf 9529802766) (lf 4094009357) (lf 4094009357)) (lf 1108007568553951430) (lf 9445872510601273245884) (lf 1117024659453181980))) (node (node (node (lf 13356032135) (lf 131954818531374) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558541550665754) (lf 140753058660456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 59930162274341) (lf 3211569)) (node (node (lf 101165338640520) (lf 1135039061720793172) (lf 101165338640520) (lf 101165338640520)) (lf 12953575599) (lf 1639378441399468076) (lf 3309935)) (node (node (lf 8412526037914533249156) (lf 84671790792716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1941725) (lf 9298276040562678857908) (lf 9150341751067296202780)) (node (node (lf 131403384938639) (lf 8117504219226196017166) (lf 131403384938639) (lf 131403384938639)) (lf 1549291054145634328) (lf 70927023841377) (lf 1080969474959999016))) (node (node (node (lf 352267) (lf 1135017069743407162) (lf 352267) (lf 352267)) (node (lf 68723570860077) (lf 999913472794427434) (lf 68723570860077) (lf 68723570860077)) (lf 1892455) (lf 3440961)) (node (node (lf 33537051025421) (lf 9372081032898448162936) (lf 33537051025421) (lf 33537051025421)) (lf 1153027620231151800) (lf 140203907735727) (lf 3383707)) (node (node (lf 2751766537) (lf 936825693676060684) (lf 2751766537) (lf 2751766537)) (lf 184724396580942) (lf 1153058410315284664) (lf 1080962877084827676)) (node (node (lf 1482931) (lf 120957285662756) (lf 1482931) (lf 1482931)) (lf 12839492372788973043740) (lf 141304224751857) (lf 1117024660258488360))))))
set_option maxRecDepth 524288 in
private def p18210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108a1a5c56d0ad21072002c34b06b210cc002843914a90d2e21c800514650b4e2bb853a84b300940324005800a0964219835906ce28da12cc00506ce28920eec6dd0c85001654c836b084a001420e85cb14622a642128005083a172c1ac81dc800b1bfc54c86fd05a627641b5800508662d620eec36b01d710cc529400586b20db421285cb084203ac21981dd01fe00120eec9c7024a27ba075c433143900161a3834b084a172c210811b000a038c1ac836906d60db41a4843314a2071c26e80870b2a18bc31386b90de2198c31f80eb04b2096c2e583590102176c52881c709ba09d40fb81f903a6059c28581dd064e196c34187010b8a04543d146ff86da270454c836b084a1bfc21085cb14611bfe37e89d915320b4c1a583470236049451789e9142e03fc0e380870c4e1bc431f80eb04b6281a37ec6fd06b20d844b346fd85b20d742e3c43314510b66219896c85a70db421982d305b2271a2d6c03b00ed169e2d385ad0a7516ce02a833506590b661ac89c085a710941b58a9913b210cc1b4837b1576172c210841d024e04a40928b5f00b602042128b5b05a60d9451785b305b2026c28543b183022bda16cc91d0ada016c24a832704620be4308856f04a2094c05780770072281c4fd818107610b4e2b6805b010209b42ed8359125e29444968b51092a0c9c118823305f2026c057803b05a6216416c85c70dfa1bfa42cc89103de1fcc03782510f2b1cd41ed88ce8dff29440e18233010209b4332867b05ee206c37f813b039d1bfe11989ef1256020413689ff0416063c43780770412094c07d854102221e52169c86310b20b4c2e386ff05ed2d461ac805b065a142c19a81d316a2252a5adcb5b06b228b25afc51316bb122c2814b5b86ca2a7c5274abb86d610cc55d8b5986b2294a369c17503c9001636586d30de21ae431f862f00092d3e5a9808495332d3c54c4b578b36071c08584dd0c96021a5aac2050406008a5a9c64b09b92d460e18af4969f0d641b48b4d8866293257ac025030a2bd254fc48b06660cb254cc369145527661b4835b06be2a6454f835f06b60db42128abb0a1e172c2108507013610cc4ec4a9f86be0d6c2198439153d2b1e35c866295770dac5184a9988662a6235ac6a90d6a0dfc1a383fa956b2ad455d842d08662b1a55dcab51576109c55f4ab5885e10e421a8ab4890705ac2414b4b805a022432584da96931ae4369403f807e0c7a06fc24f01bd2d1e06683c0960715a41748b028baf15a42eb4b4584a206725a1c1ff048a0852132c20104c92d0631486f30c42018a59fc6870d452cf6018808516770dfc311c6310cf21aa2132c2e704c915fe2b3857e8b071b9c31144bf8ace093425f85829673159c2c14b378de61b3259ac2e30bfa0c0a599c0c701b5097e0fe825e8dff19ec37ec6ff0df92cc62b382510af92cbe1158302800b020c00280e88d0f1bcc3434b2d8d8a0c42595c0e915aa189a594c307164b00c45928082964f0c1c0428b25861e2c8e31886790d1d2c8634a86e70c6d19a637686688ceb1bfc33a4b1f85d6078a580c56704a22c0258ec567097a15f258dc56716012c6617083028cdb0bb4282461d8c3a19b22e9c5690b16174a58bc1ff055e09042ac8214962b15ac2568b048ca31b8c3284b138446078a588c2010b1e09aa587c1ff04820852586c6670dd52c2e07e895e961314cc2dc4b078ab216ea340c61d0d011b9617183028d871b8c361461f8ace154c123857c8a53187c3728528960b112c24c46678df2199a581c58f0bad19be30f866f04391afe37f86be893705d427e849a960315342be4afd840215a42c7853a842707fc109421783fe085a12ec58703fa09720f4c58b0ba9079e0f3822903d118f639183d50e3905e609a81788b7f1b7431e421183fe08422dec5bf0a5616f2134c2010b1a09a2576c56d01960e6c1e047e38ace153c39d47e184020992364c5670d9111f62b38afc88f315ac0b9844f092d0c162958535075d038623c852d08f90366070822501b10c06182822106011f763f187dd0bc61f82364c2510aa2160230dc68d0952186c36446cf95d62bb4362c6cf0d131b9c34446ab8d0e1bcc35544ab8ace09442c143b18692116c0d984db09561b3437986c4875b0eb429783b08e7f14ac29a83aa8e7b093c06580de833f172c283419b8336088c0cf473b84a216021e4c73d0e761cfc1e4874295ff094c2c14afd84a6160239ec7370e7a0f2c39c4737879e0f5439b4afb8a9e15ea57cc0cf08360bbc1e085350bad2bde01781bb15eb0214579c1f515e318a4379865e834301fc0d04aef8de21952576c30708b200ac1884619810a18ac30c868906212bae22c84da95d318b4359c6dd0d652b9e183845f006a0c4232cc61b0cb1193634686b90c99195e379865695cb07640494ad395a6195a10dc02f0436021603c808495c701240324ae189a2075c0d0409380f6024a56fc24b06051a46378869095bb133c26d4adb843a199437f866e95b31954378862695af013404946338de218ca56ac6f10c7d2b4e37986348c971b4c35c862e8437050431586e70c95086610c821b05ed2b462b581710461101e15484070231054e0a28153004501d612780cb0786037402a807506592b3e12580da959b05d424e48fb91f6128c3ff4acb81960f02241c449090505360a1814d0045) (ReplayFast.packedGroup 6 0x306e33886a0983306cc267845b09b60504327c64f0da90df6350837c982f189435441418262050260ac4db0c960212311c6e30c460212609c381153f2a7c351465d8c661972608c00f1809303e12280da965b0c1c5964b8b80562e2a36fc02b0dbd2d660158b58981b02740e981a28ce706f4266867317f11936326814095d706bc5754c0b899e06bc26d8673969219ca604c03508be0c4a1a7c695069d301e2678698812b076404a4c05899e06bc0d04c0383aa300626781a0971303d45c480f095cb0de45724bff846e158234bc04d17061a5c31c886e97fb0e6c1d74b6d81622db25fdc173089e04e25fcc45f17e92fde06783c497eb133426d4b7381b601da355c30f0d560f7a0c6c18d16e52fce2aa847695d7133c5754bf186ea19c25f7c39f0a752fb6172826697d7078404e82ef0a152fa60ef81e104612f9e0938be5825208c25f1c39d07850ee61dc839e97c30edc1cf41498292008a5efc4d103412f7602b805904612e0e1b88b8296eb048c5ba4bdb803e057a256c507095a142a5ecc4cf0372069456c808697af108c20f8bd58b96111a5e9c3bb073d2f4602f8230979f0b9c1334bcd811e02aa5c4c2e70cf12c8e5918b88979306ec0424bc58aa62f125dac031176a0212304cbc90c112f2e01881bb08ba02145918310979318d43148084971b06c45c64bc7876a0c8a5c6c4d102622e32378c3070de12ca62868b28978b091c2bf4bc1804205725bbcbc116ed2c861238214864b0c945908608900f1714403825897870b9433c4b9f81f62e7a5a0c049004a041c06b8b4101052f0640385c48de3041c1d486f0977f003c1924bbd8b5614ea379c62f0c4e196431986f29777003c0494bb9805e04c45dbc08915b215c25dac62b0d122d62033c17f01ae019a569cad301251b0e0ea8608843b1b0c10e4bb383a607d25d8c58315752e3e1bc8b8e975f15745a14bad877a034a5cdc3e317352eae3488684975311741884ba78d122e425d2c00703412e8e2e5841c974302c407e80e8973f02c40744ad395a606825cec13103412e6e21383fa973301540114b978b2e13725cacaed06552e4e0ea8b930c6a024a5c9c65700f6133c0ea8699002606825c8c03317152e3e0218ae488cb04dc2324b8d83b606825c5c3a3061d11a623484750a752e261d48312970f0cf418f4b85820e021a5c1c48106492d661d3830e969700c41874b2b876a1bda594c48b0a092c960e185c4890f070c2c7446588ca121c2284ae180b6027256bc07106552a7e314858f805a0212174c58f05d2099a437c1d90c1113e626681d909f11cde245832c8df3016c54f46f7809a0c8a379c093001e0682378c07916491bb603c8b4a80eb0e6c03a46e7805a2caa371c36707011b5e03c8b588c330c1c30c46c780f22ca2241c5650905170e1ed8736834b01fc0d244858aca1212187c307061d068e03f81a28ae301fc5704313860e0c4a186c30706190c4618383108ac315842b845638ac6170a076c07d01d90c9618483248d07128446440e980fa03a204ac07b012908260fd8208812301ec048409780f6025a191c3090645020e03c8082810f01e4043408980f2022233cc20110dd194e34186528c931a0c32446178dda185a327c6790c9d18e633c86388d331bcc34c46bd8dc61af235dc6f90ded1ade37c86ba8cef1be433b46ad8dce1b1a34fc6e70d591a5637386948ce31bc433840158de2005234ec6f10dad1a6e37886b6869f1a741a746998d360d3a339c69f069d19c634c834e843b19cc10e46178ce2087200ac617002918261b9807b15ad12fe30484be968f0e745a341e98ad207a258ec2511639126e2b5849a960b15ac5824af98ad22be257fc56715fd2bee2b38afa8e77159c39d426b840209aa2eac5690ba916062b385808afb159c2be457b8ace15ea2ecc5690bb102ee10280ba842b07fc10a44998ad61262566c56b159912762b5849c892f15ac24b4139840604e2565c56d15950efe2b683be878f15b41e343c18ada0f021e2c56d07891f8e25e87e2965701e407d80b11656022236fc30701ae0e9c031830f0d0e1882349c3b5069e0c8c34d86f30d251ae635c86de970301e426781b91695014e028805304612dfe26684f896f3009c5bc4b7d8d8a136a5bdc3cd00c5189633c86248c6318c433c86a907012de606b806296ef012412c4163832208c20adc1d10037058c00d815a96eb04841184b73832a08c2320c6f30c81040e520810313d92dc612482fa96df132c264844b0939279e4b28a1d0202279a403c6210c531bcc31448058b3613723fcc8050ff2178c4034b6d874a02fa578caf103ed2dae2e681e10a0d03fe07f810b0206257a07fc96d01fe27ba496c43d12592da611181e496cf12e40af4b65802e2d7a571c18515c52d8e01c80ae96c3007c0ae4b5f803e0562087c10f01e5186601884590c312d6e1cc839511151b3636686f30d452d661d18b2896a308ac17d4b2d95d611645964af78c26183412682fa8c771b9c31d4aef830a2aee06b8069804e01a2133c20104cd2a66129823093b3145c0cf492d8b961082437c58d04cd216612582fa8dff2bbc36546fd8cf218c232ac6550de21972357c6f30d5d1b76030866386f602ba1e1c56d0785196e04e804f015d190e2e5843b084118fe21c83868b8b00940424595958e1a9a2bbc56d0ad2)) (q (ReplayFast.packedGroup 6 0x19644b1832b168e008c09781af0ae225d265fccef197d33c60108158997f25c422c8033197e25d2677c963185e2d24575897099db04a4675c1e115c133a6351868711a9339e6738ae105c20bbc3084ce785da0b7c3084ce58382201256ec1af15b9308e2668c2299c70784094809c8ce70c1c33941638316058a246c0b501ed05e6246817896f7075c0d78b7a97bf07246404b7b97be1bfc5bd4ce188be06f426d4cdf83ae13da66ec039039d336e34e86ca99b3013c01c8b5482af03ec08389ee8293055c0a44bc180322f020b0c1ff0406058266bc10b14813356092809d003a03da669c56b0ada016c1984cd1820e041450e46b187521ac2562c36b06d22b122a5c1310a95333e2b5833097bf04c45ef4ccd86e230da5f8c3e309a22fc2665c205040203d2318c631010933261d188d2998f18a46624cbb99760c3a662c6a3070915662ac8214998703e41644c818416006a60ac56d019e08c2077c2c101de0b2259fc69d0d4123561d388d486230c44326cb3f0709152e01a864c83bb152c0ee40ed81f603b25dcc1c518292d5e0d68bb8961b01e45ab40758ada01d211bc23716192cae1b98b2a8d9f06bc3674bad80522ea202ec05d17590b5e01c8c80842f0b5c10b4c75894631d2462c2d71189120e251848296fb2df41884cc182520bb404e455d848a157245dc55911752d1e2b68b46963b153c58e4cbf862230d659f8c2688270f8c209466d8cda140a608c36d18692c8e0188b2318712fe6237803e96f706f45fc46f58a5a153c24e84c48b3f1a8431986a30cae07546088c7e86472dec19145298a521bd42cf46198386186265cccb90d4532ee3448cba997b00240088064978f01245e34c178092189c3488bc69577305c55d4cbb8d4a0e1a35ac4331872041c1d286b4988b18a46224cb98d0e2d62326c64d062132de0ea836d07021aa4351800f0cae301265ac0430dbd18de021863715c932be1cd83be854f0a9c5e14b0d995e2c3437d4bc786de2f1a659c0cb01b5279e2c3859e81ff03fc4f3453f8a7e129c2b0c23f0ac132c63258086995f150410442138ab2084a656c1b312e516262a6857a85870b0c172c2e504d5158e17285068ab7169c30842178b12158a0a8c2430ab6054410b4cab856e0742123c553048d030605880c0848f091c2c04ca982e20662653c2b10601329601c820b031e0562651c1f5047207da650c36b009a076404986330d421b8a64fc1310ae12f260178bc881d3018405740b38c56160c57740478166030c0744045808a011a64ec20b03220562629c10501112e3e5c781d90cb9307e3198c528c6f307c31b465d8cba07d2618c4d11861326e12781969933305c1c34c9780c202040574c958272008a5c1c04d1705324e06a83a507bd324634f86a4991f179c4464b61802e2d8223cc01f08f20cb2646c339191701541964b8d83622e3456c8b8499132bcc0434c8787ca1b9a642c2430421320e02d87369903062409a815887fb0ff4574808698ff07540494c7d88e2119c29d438588520e1263dc381000a0e1a63cc36b06d22a8a63bc03b063d31d60b58c7388921212638c05b09220cb2637c36b07051b3e26786ce98db06b40424c6b82ba006c09b820f0a7531a60d784cf07061b3426d4c6780560c3a632c46b09e1318e1db8c6181720e7a62fc5b109e12f4602e8bd081bf01bc06f4c5d824a03da023c0470cdd316e42183d91065316604581d09843016c1954bcf80c2036241cc04306da30840314817802e2f6a40ac0f5179e03c2408c02102bd1bde1b986f68807100c2ab85b8901f0cb41e1454b85120a3c13e886884f3152c0ee876104de1d920eec54b04e609e440740ed816200b40ee80ec901b122c28281e300b60f04198454b8ec6203414288168a8b151441c8547102115162a585451029206662c8823102a09bc40c4c5998b2205c13d880e98b309d4143880c981701fc60540c9819203140114c578062021262ac36d0125314e350838098a311641884c4f830207d25ffc04d0d5121fe066802283bb077431680888abb157410b4293852609e443f4b27885a0e161b4838491cb0db41c048db967e0c3246ac033061d1bee2a08bfe8c3b187437d47bb894a1eea469c031164d170e2b585690a050f46021806487930f242e188d307a20f3446d48d391aa0f5c47245c387b2170c1e988d2989b014c03b4c4b8fda22f425388c887f70e941fd4c49899a0dac3384c1b98360e0a623c1c309b90fee0838c3915d20fea5d3c6a307011ac61fd8ba70d6131163518c3e98870f8c1b48698980f01fc6034c41987e1a8c3438b90987f10cc1bf4b5396a602225d0c3e517412e6e1d28b9a834b133c0d24c3d8386021261dc37f0d4618a461cc02d020e020a61bc049064530d621983a306fe2cfc187449789fa05d424b44bd897a0662619c017003e0582618c1d7034530be19d80550e6d1b263f186c9063d3056017845b182923162c4825e917f0b4417b48bb85762d0a3f5c55916851fa645d87ef0fd612843f448bb917e129c25288ba917f231425188be985b0d24615c6a507011aa61b683810d52024a614c58b0bad309e1b58380984b116c10d4c238ce21b2c26e46518ca219aa35ac6fd0d69308660b837e983f160c5bc40e78cae18a403c84cf03721a64043808501ce001c0d24c1d81ae02fa354c6390d51) (ReplayFast.packedGroup 6 0x24e32e8092973730e40838b9a992b0f8c21683fa9893142c28285cb0a492eee0e181d517752ff608c80f297b70494210478586d630fa328c04f0139113e0b9844f093115462a88bfc8a7317ac67e4531849632ca1d5c2090ca2061a13cc5390a620eaa0eec27903ba1e143bb82710ef11e1614182770f0924365ed877c92132424213890c97b709dc1478788820300e45ed8076810704040414933873a033405d434980da24ca073c6291a9e002407341c5805e07145dc83490c612ffe02d832c97eb309c35186310cae245e00385708aff15fc26142d383020b4a33dc1ad1a450116022867a921f15c40eb86558caa07d2036c90f06f602bc48b837b00da00cc366891c92430dec055406d86f6243c055406b80da01ac0114917921e240448b81ad121e24041ad8bb51239243e48b892117ea027c487492186f602b41b1835d06f600cc48e490f9242243c0ea8bfe869b0d341ff4bf5806e080a5ccc6330d4230fa488c0f901f6332c4884203840608145cc46cd809e1b323cbc79704f61e12574c08b0231192e02d8c21065a2d1c2478c948023192c5fa400b80160044624446d88a62e02106c20d08da006a200cae90801353e0dc8084998b310c6624d4d824a02726a5c125083d35260988a0a9a8f04940784d4586120f8c1a7c34f178d2efe084859b08011b6e1d287128d2b13341b884f70db21b6c32b8695177e30026a1c107170a2e6e5cd862c8d9b00ec5aa46ad88b621220d9c6cd17e905060d98140895312a435686a497371acc5cd4d41885225ba425c36b06d226da424c8490fb612944254d3f859203bc0884d3d8f221ebc2f087b08ecb1d943f082788ecb1d8407a87650cf20a1c3b94d3b9192230c25287ec9a53006c5e08d2896570a6c07b472f9656235236bc0d7074e1cba085c10b0dad2cf62188b3c9a4713446914bab87b21dc2595cbab165534e619d832a9a6f094c06d4d3585c6141a2b3c56b0ace1322691c0311a45152e08d854a9a6703d405c853a999b3334348862682f301640bc4d0399922b22596cb2d1a0534c64aa86b90d4e309a697c6b307fd34b62aa85b89a572f441de83309a530a8c07a4cbb997618aa446c5dd111933a667488e49a4f0c9c1e44d2586da18c2691c3791a43076c379c6f301092eee042862f0c4e19643198bbb1801347e33c82e90c2534761b484291679341e68385550995341e26584c9089611ea048c1d302360242398c73307321cc2191c049064534061b4842d167900ce0198d071a01346e0c78ad09a0f070c5da4d018066341c680862a9a0f00c46834b53820e165c5a94d198c5e1ae46284d17826e008a68ac1d1041608c23dac4a70f69344e105825495e72bcc61e495586d62552683cc6d142529960dd81ad14c9340e3428b8a99771a245ac4c0d899a2e443628ce4964f13fc28084c292ab133427b44138766046c209454b8766108a1bec43312aa0dac1be430d87e20c3a169c45d0352152a0f2c4cf130d0696118816305a6130a031c3a308660c1c59386a30d0e0c341878003188500ce0f280331a0e25240318a4306160d8452084410746109c06c83ad01ae1ce2087c2f51495018e4a48a4700560c2c5ac83a70d1a1a2c34786590b7e189406b80d9197627b40928c0d143607040318a41075a042438e808b0e25018e0878257141606940314cbb816202fc07e8361148130360868a0b01e603c426781af04ae00746064671899a0dc433841a5801e0692611c1c10b36308a2ecc2e30bb100ce0f280331a0d32e602486de807b12541984033806600ac6898ae7007a0d844ff8c67874610cc65d403d9a2600cc65c8d03184e0e1c1b080eb06c20e1c01e8be58866283201ec38106d20e1c1b0805b007a2d545a68ced084a0d2466981af0d9e0e9c633868d169213742c98d1509160cc41de816317ca18fc2198a550a26172c2bc860c9a2b10cc5274cb999721b8c1c38361086628da689c03306c22944688c3a90d461a1c5c546ab81ae1aaa5f0cbe10a75343e09b84509a0732e40194c358af2130a5f8c4cf035e1372596c07f17e100ce4a8803315ce2502019c361129600cc4a98c351721255603e8d02806725444a184cf035e00ca1d4c433070d00ce4a5830b00662e441d48b2d0d1a253c5a484dd172e166c4aa89450a2607241d688349a1b122c1984d0b80662cb2357c1c10b36135e26684dc861b0d3434386af061a135c1fc4d098b9e1642683c0af03cb027c0f2896a97cb2fa404e817917c9341615b815e83cb027c0f24d0387ca3122680c68911a933fe22f8459140133f6143823699f702d40114cf983fe080c0af42118296090c15b821099ef12046284595870216540fa4cf5845a088c06d4cf3868201da677c18f031208c266fc0c7046107960f28367185b33a41c041e592d2027c0f24b7d899e06cc5ce46ff88b2133c0d786ff000e2df20f2c1e512e5261635386b9130907960f2896115cf2b9c01a845f037a1a246168b7c83cb027c0f24aeb99d22c9a37fcaeb0dfe301265fcce9184d07960f28972930b2614628c4d119bd07960f2868d0d4e31446178cbe98a325c40198c50997f309c4ba41e58072013c5a48cef197e0cec0c9807719e6258c19580cb065a123c26781af15ba1374229859301b60884129824b03ca132c5708521082e106c3084cf3809e32fc19d803919de))) (q (q (ReplayFast.packedGroup 6 0x7545dd84cf000e0004569476184f61d82410c821104927960b786d491eb072c27848ed91d623b42f5889491e710b442a489b89f6184242bc1c30c61215659d8c3c904723cc47a85eb1135208642a88230bba208242ac5e50bc2214a412c857104a17ac42a49bd848209240af495f81f60cca405c80b03e924fe11482210339249621483e3183523ee21b8a1c89b7070c26d48e980aa0cec03b4805837a05fc5c744a394ca128c4b143d18b3e25cc509835d06ae28bc5238c6b139a0db40ea836114a220141e88c54900b0d845cc8a508b3f06b40e1859f14251f1e1db83308b3f06b41af8a0d187218ac34488d50b3d1d6e3ad87c70bce1eb23adc5e50bde1ec22cfc35b140d0cce4f28067035a257c0d7880480cf019c199835513d9019e4f989e50b3e27a419989ed00ce27c436786ff127e075405189bc8d53075437f459f86660d444f6405f80be125419645118a22141a199c06713e20ccc4af859f13e6186463d83330b1e257a2cfc33311d2257a199c6a913d20d6c19944818902075c34a43338666167c4de43338666027c49f459f93e60db41c0859f13c91aa6199893f013e33a44de433380ce27c4199836d137a1aa44f78433051f0a3c1c346a986f60d7c019835913d10cce03389f1030a2aec1c0428f830a2aea033c33313d20d444f6828f127e019c02489ea86670a3c49f8067197227aa147c33300ce27ac05289ed013e0d9c4de8c1f051d0cce4af833313d20d441ac89ed02ae31ec043433380ce27ac01880850c4e18cc1998b9513d90cce03389eb014626f4147c6c313c9019e1998c2f13ea019c1a880a3014a27a414789bc80cf0ccc61789f5067627b41b58067137a027c5ff895f08fe1aa43ad89e906b227bc0ab8c45010d1aa661789f506b627a44f280311a3231b2033c9ed011e02ac4028333185e27d41b5806713c90cce4928333144224fc4f6835d13d200cc4de804311f61aa2510c333144202844de4a2186a227a449f80430dbe24fa199c92513e624fc4af8b250c561a24199835116b227a2199c93f124a27cc59286290d4600944f68333184e34944fa8c8313790cce4f683331a4a27a401989bc924b0d5448bc363015d23ee0ea89e491d31ad41af89ee900b0d8c4f946558caa327a147c95f1a4627920dbc4cf036e20120c1c183051d23961838b2c91bb06b448b8c6c91af16a429d487f8882111c436c50f033d1fe60fd82d115b6154a3eec5f1185115f6126857c8dab0bac66f45538a8e0a1c10442bb85762c1a0edc55316410346068887e8363076c01781b10de51b066648938840308041028c5c8d6f00945a746538fba1fe42f085eb0bda23ca2b0c3931249136e26684db0d961b5431986fd15ca00040424011802217120b3c53d02ce177432986ef0ac1024e0ec83790125118e22486c10d6e118a434ca9f11c9202e32f86571739201e0c288068f7723b42ee88ee86330c641d647b9835e202a3d9c7ab10da1efa3d4c2df06051e9617185fb06051d663ac896682af055c585896c894300e4250475b814600ca305c60b0a491d660838a2887e700cc055423f87e608fa251ccad12c112860c487ba847f1ee43d283f10f51061e0c384a30f6d061e0c3875909421d6a0c3c4a5094e1eca0b3c23f02ce061a3cfc5e90bbe1f1a1c5c38b0f3d1e664348798917b1eb43d484a70ead1a0e34188bc9017075c40543f7885a2d321f9c3f707e60fd446e43f791ae0fdc47448f985c204b23e4c5e30f9123de3d687af0bba1ec201ec05f007923863e085dd0f8521b62f487c08f7704d40ae479b86f21334470425b88d6132a0dac9f1142225c4510825b036a1d8a3aac7bf0f761d721c5c755094a1e6a1b2c4e1062e0e2c1b246838d06230a434c755094e1e7a41fc52f0175128e3de84a30ebd104620888fb11f11ff619383c2897b094425e43fb868e0fea3fdc4fd15c106ce0d98c268f9f0db42cf83828f9b195c60381d70027004c60242138296084a3e5cbc7146d103e2078a2c889b113409c464f882e2fda2d1cd2f0da116861858cff081e2972293c36f1a89104620887fb09421ff2208c4a7094a23da207c40f14061174517440f88b2116c4fd4329968e008c19480d1078905060a0864f15b90f460008c10852b141c281817509310a460f0809c851f0f4431086871759090e253813f0a71084e121821284ff168429385a284fb09f413b8291051e1e3213ec27d0eee0a54436427d84fe09f43c1440d852209fc434440b881620ec3e68411108d102e20687cb08161f3a206c40d081e20fa138c27105160a0c4364d5580760cd402a8076940305fc0c28a008cbb179432e4179831605e227cc37909f1327e0d48c9e88a3119c2284c6b814200ca106c19104192f8e0668be2924b01b44924c2b99f231aa5c9c1af17252de627d841c9073009c21980d710710126024836716f2160c6154325809a172c283850303a611fc1924671861219c26a9c6290d460ea25cac0310c4516b619a8055032611bc2d68b9518ed019e2cf8c26805300a40334451826e12442284c7b8c521a8c63d44778a6e11da6a8c66d03c5311e2668c469a4307641d8409586f20252470c1b91a41237e46f88930bc22382532c1c314c90ff608383fc9a0b070c6644cfd9a0a05722eac4ff05da1752665c3a7074a264a44cc5df112d19762ee85e31131) (ReplayFast.packedGroup 6 0xe04024893b0c460cf41ac896d086631dc1d0804f007601dc06a823707c20ed42b7896f098e049456686508fa70e044b9835b0c471e0431183810fa50b5e1168c0f05ad1f4e1bd896709aa1ef601987b792b232dc4b146fb965603c2311c3810c461bea318c12f0045188e31186308f4f072c632463186ce00b431846fb870225cc1af838112da1bec4b347358d46195c39a47a5984e1a8c314865711ba281a3cbc6b5149d188e01886228f0300b431146c38d6a27fa2a5c5cb0a950e061b0836306ba1e5c3c086c30f2e0e043c0c7811386270437dc36718811b0e37d8a3a87030db41c086a30d421a1c31986c31722281a3d1c00f15c90c9628983248f2f1e044e38a510f2b32dc506478d980e2e9a240c1af09011e06024809f06c631ac1ae89468edb35044b6476597aa108a3afc2e30bee30a23a9cbe701c91cf60d783d08e6b327c4b146238b3e188a36ec0250056259a318c63112cd012602486dc8e2f25a435a8a368e2b046c0928ba106651bbe2f487f08c63167c31846dd8dba0d8c51d86ef144a0dec01989c30df732dc50446ef80c21bae1bd865586ba02ba325c1d702fe06a432a44af82e212bc58244898b3e315a0bbcbff0912192a0b9c17302ee008a374cc4b160a34ea349c30907c61a4a372c89b0c29151e19a8c2082270a1c2a340d38136034a045c1130222022c160416f82de141230ec22516a1167650d8aeb143d151e2a385210c3a1672081c10314351b560378c9a8d7f30243628ce0856f0adc62c46bd84921b9235dc51d0a3216f2340c1d903ae275233ac225045a06722fec2270bf919ae02a832a881b0a2c206463d849a1e920bcc1df02f10a262a682888c1309b43b2432586e60c92300c02d16a517f61128d2a8acf159c5b7455d81ea055a17fc03301590b7612082dd052e0bfa29fc2290a7d155e15282e88aa715342c585b88a930b7c69a45418732111a29fc223060514f616f8b690f51148611a855289c729c40d6899089b306b453d4485835a00c40ea860889070dcc003446183562622202c2490f510f5e1f2867087ab0f6446943cf844a2cba1d5c0551a710e7e3e78980859b1e5c13782870f190b2e4148827079e20b2102c3ad073d02e640a8205017231f2151c90d0ed90a7e08c813f0f390a360ba8b050a050a26300857c850b06fc5114283909a21442f1884084ff2a245478b23131d09ce08b825d81fe1e72121c229093219b211dc37707c62e4a049c1c3012607640008af2846f0d9c1ef8c9106fd04fe668813f021225b2108ca11196e272a104c63d07ae0f6c41b4207835e258a0ffca0b0372291a09fccd112c901460288cfa827b06e45d28d4e81bf092c16f86d50462032c21140dd867a0cd424c40c784fe1874104408d899e202a03ac89100ea21e406e80df105e023413680c711a20a3413a87a311022d0c108852b0fe607bc5f68862818f22ec10987a30fe609cc1d5408d81be20bc03a887901ba233c45c808d05722ebc063408d81be20bc467807510f2023437586bb112222e42f788d10c2214f4511829f056e22043d183f513cd037e06e88cf00ea21e404686ef0d021bac35d86e90cea224445c85ef0476037c09e88d10c2214f4511813f0f460a8444082cd0b0e09740d7859c827f0fd413f81f109b21fcc0a888c0827b037c12281ff117e0bdc3e982cf059a07c443188810fe62794151891881bf0a2c14488d111761e8a06ec7951171023645c8283112222e42f7808d0fe603740f8882e811b0f3c04688b080eb233c45c8075018f0f54457408d80de1cf203ac8cf112222e41ed87350bde02341e788b10df6090c2a0823b00ea199c33e80c680eb127c104813b03021fcc1278ca900e9031e44882430bde08ec45f82f70fa60b2c167886301362c4c11b408d919e224445c83db0e6a090c2a085ef04761bac37786670d02082445f87d3018e04ec10380df0fe604fc09e88cd118220bc271808d039d090e14282870f4623441ea88af079e10142ab824281bb0f5429f88af118205542ae406b849e032403580dc84270ae410942fd82963212141c3db0e69090e1d7839b116108de1ed83cf0e6a32cc458413f90f204fc46784a70486234414182370bb617bc45c88cd05fa07bc463886309fa07c441784e707321482141c24311a209bc1418881105e0a9c0f788628893090415582fa875707bc44082a710c50bf611c844902d604fc2a482090cca19ac35f86bd0906121423081ef099a0dc40f88b7f19b61372158cbd1066103965ee809c8133023404c406781ca019a04cc099072627bc4f6409981320e4c04680aa813327ac27f82e30bfa0c0c124822515be1c5c158829905fa02644f885d70832106c66a83ab072602342748525015e0fcc66e80770e2a0cf44f947158f4e1c521d5c9eb09f6026417185fd05fa1c5c14c82b115be0c0c112824913e2175c27f8cd504da0e4c04684e90a4a02bc1f98cdd00c2127c1268249046601dc25c833d13e61ef43af87b70ea61e042a4813f075527ce4af896693e3173c09680f5003200841c9808d09d202bc29281cf16ce01da4f5c5fd13d527be2fe84ff13d527b632d80aa8e2f17f418047158e2a0f3c38b47a787b61e9a3a9c16b02da1d4a3d3c3d30f4d27ae1c984e90a410bf612082ab05f905d628181750a0d27a62278022904b143428140078386)) (q (ReplayFast.packedGroup 6 0x2c0405780ab00aa01cc1958c8b0106063c2ac818919b209ec5688c15060204fc33c83bd019a208c55a8c29029a0a8c3ad42778f261e2c137877e84bb06d4089808308a202bc01c807304ba09a61018276836b044c272808302260a4c07f82fd03b61d7413484ef03690bf6041828b02250a4e2778bc1104d0a2e277801a84ef170c2d585a50d8634ca089c1190225099649980228227044c287830104ca076c089850f015e09dc17e8073191613f427d828b10420a4c447888d08c10a4e0f684610bca2182145c28b144509de13281db0226143c0578055010600e41ad807704ee0fa4149813f13da13fc3bc42938eae04fc3bc427794460a143bb8277030e13ec1938447117a107455a42818eea0a4c435828110ed099604180af0226143c2b08301027e02ac2c3837f031e01cc64584fd09f60f044f6844504ca0b3450d8a2311f634f22c3c0ab0ac201543b9808306fe063c039818916ea1fec645437f810613a400d4113822613c40d380af01060d6c09f811901560dfc0ed814b0eba1ddc223879686ff09ec1808083007201545aa87730f06158c16684471436288c47d87aa84f70bac67541138232044c04184f1034e02bc01c805516aa1dcc1ad813f015618745b582fb19de112412680770f061d743cf85630c9a172c13d83f7148909ee3d7877d0f1209ec1bf4113822602ba2b1c2e90ac61f821bfca1b143e0da41bf86a30c52021c2ce898a822713c402a8083007204fc055811303b6052c30a879f00ed044e5b585db010613c401c805516aa1dcc09d84d50f061f841668a1b0f5a1e7c32685cb07ee1ebc3c8877d0f12161c08947ad80aa0404610893302991e7e220887f0b96026c20647838f060ba42838503013603c43c080b51a351e0e07980f5024233bc3c0477b93722b2435a8ac28ef31e7c69e4777954a340c4dc47758f421e1c13d877a859b0b343bb878304ea1de22f5c845108617ac40e475780aa21ca0b3c7570f5e1eb43d888bd02ce1dd2439c4fb15f20cc2431c70f17561da2230c86303da2242142ca23050a11823e4c8f70f3f1e7c3e487c49047017421f412382460a4240cc8230cba23c42f088968ee715b4667475b8eb6286a3b1c17503c6141a33ac6150b922ef20b7c67502de0672175c2ef05d6141a0b7cad102dd1d864d2889b134d09f613e87730ec21d8a3dac8ef11d6179444a475d8eba1ed43df475b943e288c218875a8ecf170c01084eb1a122f82206c503064e108a145c28b04ef041408489b484e309c440c840d10e609dc43d428b8f421d9c145878e904f2e24278427185e209c440c47b3982a2f441954797827e04643d9408386c6020a361c2e90ac6099a326c50f16d62bda24aca010fd90f066768cd3092a13f43a9421b90d208b41e0803c8377042c50d4083815e237404f808313fa193461780830d86209c0dd8a450302352422e821a8d87020c1ad8a268c9b2344041c8dd013e0d7c04186c312c10b4e1b48c128107237404f864d005e0124617808306be2f24315868917521e5a041c64d005e0b4c1af835b066628a46a980828c9b0d7c4b6835b11ea259a169c8dd06be0124617835b0c9a049432d81d3121a0b4c3cb897085a70ec4169490d945a0ec44b3464d809230bc486864d17961e5a48cc68f0dfa1222326c64d12d90b4e1698962921b28a44b38a2b198e2f2247ac03518cd23761b180aa91b70ba45fe464d806a25bc4b8864d175123464178a34919f20bc463c0491469230601e823091772b1c5d948b186d20db44ee46b188560f8c3584287850e232a029c053016e008a457c1cb190122962e4860c914700b4629482f86be20ba44dc42b13590f7625383dc905f0d6c4178321148120be417804d06e60c845058c7f0c6a1a1c5c88a26905f0d6c1908a4109aa20bc2cf8321144e1354664882e9133048409184a116ea33bc6404881835a208243cc82103e2228c44c88a48beb17d461448699aa21412417c869105e0d5c19089c490d32564417c82f10d202844b948698642291a087c10f1435209e41389a8909b112417d824d02be113c208482f86c60d54190896a904f0b4c4bf481584522c1433648118c52195c46e480b8062215a3f9c1ad17e91d6e3ad879086430c8402445b78b6e23d23f8ccb713051f4e287850287d3143c223438180fe0fa41c0471783961c5a3dbc4590746236a3c0c01910211cd63518629090d1c5e2878c5e8dc70bbc1484695805a215a0b9c17301b9060e01581828ca301c44594631996e29ca311c50f0601134e280860e815b0dec0564029993200a2263c08f1241120604f89d287c3075c602438189a61a62024c381009225a42cf83e110d2270a1f0c04906f60f840198a25090201241c0896908660fec0248381187625a2240c359146d0f861af838100921c5a1b3c5070136108211bc44d01a101263c083810fa61edc3118359070225b44b183810c46012449d87d3046e081c37186a30cae2cdc027803b06ce0c241bd807f099e301c4928b9707ca25bc4bb83330b96049432d842303a62f8c31881a086fb172c220408d837a023211bc38112ea08dc6508958846f1f4c1c08975046e25c42408962846f01241c0893b07c21f4c4ba862306ce0c24237819306b225b4103896303ae30fc1be86950d4a0ccc23f869f1a1e08da1f0c38112c225d439a8c26846f) (q (ReplayFast.packedGroup 6 0x323a063c8b9116e177445a40b98c3e15f406382c1017103be06883c6818f187c2be82708173286c4c68a8b143e2a1c02ec03106210086041802106b60d8c02e80b900da0d244828931035a0d7c36040b9891620942c5850d0cda170c2358451017217f42e5816309862f142a688170f8e14ea05cc50d091619b441285c308d62ca42288c290bea1f742fb8b270cea06440b183bb05610176010850d01060d8c1ad87a706be01740368349120a06ec49c405d80421434041846b0916209433685c306c630bc228805d0bfa172c2e7816309862f1440b8331076e06940bc80a880bb0084286808308d6319424588250cda170c1b18c2f08a201742e480a90916016c0bc8331168e053426185790ae608c41dd853a80bb122c33685d70a6a14ac10d848b0cda016c0bc8331101a2d1c112814d0afd00f60e680aa80430d7c04180b9122e008438b803d088e0174142830305c60b84210405d81061c5c22380390396058402a877308a201742e880ef018e14ec1db841c818f072c10785b505820b9c210405d81061c5c223805d031e00e40e58161094201543b9835b08a208c41de85fd01ea16d42d480c70a7503d65bc84f080bb020c01c81cb02c212844578bc106c601543b980ab19da2f9c118805d077a2b5a01ec0830172008401e8363050a1c5c55a8445122e01843d480f5036a0b844f640f5850a1c5c0e5813b00362f0430f8b17052e0ab41b184f101ea2cd40ab8166807b02e4010891702aa00f40398c8b0226139413d88dc8227020c0e584f109fa020c01c81cb02c201543b98363015627b444c8159025500f604180b902aa0084110822b02261c5c48b835b04060eb401e4203810600e4110822b00aa2dcc02a832706c62fac05541558172008448b8155036b020c01c81cb02c201543b98cef031e11440398c8b065606d41dd831909fa0d8c4f64155810602e40e589170042128402a877300720584457823102aa032c56b41558106245c1ad8021017200e40e58161075a128402a8773115e08c40898717088a0f2401080830172072c00d81130e2e2ad422289170072058402a877308a2033c1dd8319185616a41b189ed09fe05542c8877b0542098c0ab88bc8227020c05c81cb00421c5c13f40ef8b52098468440df84061d840d68a7f085629f205ecc5b0e4100f622280db079100860418471122e01543b9803909c213ac5aa8021007a21fc22385cb02ea02f42c0829f0a92037c151840d17ce2c7a05ec021122e00f404180b909c213ac01c805516aa111c2e581cb044a088410582f9053e094c151840d0f3e03ba01ec917004202f401e40c7877a02dc102403d810600e402a8b550ee613841b1808301560d9c2e78c7d076e00f45f3841e817b020c05c8917004200e402a8b5509d613841b1847106b6072c2288221031e32941058293017a02ac06383670b9e09ac1d68766818f049437d40bd85920b041d68d3f022210846318afc804311040418471018e245c2c084e1017a152401c805516aa13ac3b9835b0606183408985c90041031e05e835b0172093417c824b018d09563dd88ea818f2ad422284e1075a23ac46c83d90e8102f60418917007201545aa84eb09c211c43b9835b017a1604063843f0c1e044c2e485cd00430eb4010813518fa2f4c118423381a20f22063c08308e202f405c89170b0213842758615156a01540638153168e01cc19540c783960df205ec4410106245c05c84eb0396082c0c782330446089401c805516aa13841b1877306b609b409d84d504aa176c12e83ad06fe282c1be80bd018e07c40d68ccb0fe9031e2a2884f1026031c41a40bd817a224a1bfc3f706fb225442081f10fed095604189170172082c0c784e1156a2bec3288254818f0fc406340bd90e202f439643198b8613c42da88d685fb0bac2e88422850b0924457412b82220b12077c0ef025509fe30f84ab003509f63d587bf0bde1e4a134c61f1662006a101c43708622a140d689ae82b30b9c675415590422064329887903e219742f488a6822717242e68c7d17a2008c05b839d118102e61b181550c4605542a488590106044c2388b0f015e015401c847308a6114408c83010c3a0bec05584ed043e063c126815900ee0c6405c87e10ece11040968ae1040617dc69385028407046409f827d0c1a14043aa827e8173020c05580550ee609a405c879f1149055608984e10106046409f8113050a076c0aa82fd088e13ac3cb820285fb13ac14f42858226138409f81190f3a02ac13d8083023204fc057811300e60bf457d844709da13ac149879714460a1430442fd822613ac0578113063201cc055827b0106336408c813f007211c422884ed02b21e7c68f87ab04e21d9c1fb8a1a854701543b9803900ee0cac0a280d119dd07760ee8a1a853f18541be860e85270064678416f927e09240b74203850a1dba0dac05f0f65044e0418113040602bc03781b509ce1fac00d41b5822606d410180af00e22bfc2238c8b09f601bc08c813f06021e643bc8a5e8407044c0578071053d06d608980830a1e0a4c0da85ab168602bc037828a836b143c2e18083015e00e402a820300e2322c02f832b019606d412e42698a1e020c22880af007209a2149c85916d602aa12ec6130c2a173454c41b58196143c2988d3709a621fa089c119022613940da811304ba) (ReplayFast.packedGroup 6 0x8403a882f00a600f402e85f70a1e0a341b182890b5e0d0c0548a95155a1bc44d0405d86b6020c417802100a601d4287803d0b6202e42d286c306c606442d783411056052c02e8119027e09da05cc0b901be03d41ad808300ea143c417802100a600f42d88363032216bc0df80390822113c10d815c81eb0d6c417802100a600f403a85b10a1e02e41b1819101be16bc1a1820281bf20bc0108053007a01d404180b90b62076c1454075810620bc0108053007a01d427584e50a9203d2054c16f189501d61b18075017220bc0108053007a020c0578039015602a451c80df09ca06240c7804f19c602a401c85c319de2f9c3a980730d06113c28080d10845037e2728411089e13bc0ae40a98c3e2c04145407586c60d6c1af882f0042014c01e80ff1602020c03a81a70396139c0ac80a9088a0402054c159029a02a417a8073111501d622280ab01be03fc417802100a600f40dd8ab5022e20bc0108053007a2c04039807482032ad408b87b481bf20bc0108053007a06ec07f8b01127e30a421f83430202037c03ac8b51112179403a40ff905e0084029803d09ca03fa080c343105220b42f7881a81ff02e4417802100a600f4041836301fe0404089811702ea140c24c852d0a660d7c2dd411798520bbc176865a82270d8c0e5835f0b52006c51f8445057634a40ab827c8203020c1b1882f0042014c01e861f16361e0440b82211852140c5b189e881ff0d8c1ad80ff01720084041882f015204040d381cb02b2053408982f5113a227c25387de82272aa45578a95134222c459e410180722f045b084a113d221a207fc82f0042014c2c4803c817320bc010805309d600f2029c06d126d00f60108083105e00f405c80530a1e21b42e5854903a60a340ba850306c60d7c38b84f1089e12640d3853304ce2dc4224815f023200e41a282810255014e48b80b9007a020c02988dd009e338c07ac301050a0c0a029c35b0106245c05c803d0042058427685690ba2173c63e80530606092c0da40b9807a008404180b90a1e172c309860f051a05d4281843b048e1c5c24c835b0a5a14cc1a0847d0e761b0c08081128173020c48b80ff0312063c01e88dd06be111c0278ce30172045c010882f06b60d2c07a84ff0ea503d62238341147e069407a40ff807a23741af8917088e013c67180830172045c1b18039004220bc1ad84e906960d040d284a1003601dc0b382450ea502e6041811706c6245c01c803d004220bc2e184f106b60d7c0e58155009e338c05c814319de0144039856301fd02e60108117122e0d6c1a0808309e2072c1af835b004220bc05c4155905e0084041811706c60d6c278803d122e170c1af81cb02aa17441748341007202e40a18cef00a203fa05cc1a5189602e20aac02102ea140c3b1849904560bf429b83c2822f008404184730682138401e88dd122e013c671835f010600e4010882f0b860a342e78a3f18fa014c03b8cf515f6111c374815511d903fe08b805d01fe1e1c3d082750f1d059e24d84ff0fd22684559888114f102e65598a8d155a1664465405d931a2a2c3788a86807b0084041882f0172143c02e81a7039a072c0b38039040a0d7c1ad803d0a922dc44268aa913422abc54a8d1d155900f61ad8021068200f210dc1a715d204fc3ae81be84171e042af820a807b020c0b380b906be017401e850f16d620bc01081a7039a072c1ad814d0b8600e410d8143029633bc0288ae9027e1f84166421b807a02e4287835f053e020c02e81cb03b6059c0278083007202e4102835f00ba20bc01081a7039a072c1ad814d0f0227a43e98ae905d20a02105cd1717dd0816276805c807b020c01e805c82cf059c02e4203989606fe4d08aad19922a520b3c083039a02ba02ec0b90a1e0084041882f06be13c41ad845306c605842e188150b9231f448b805300ba06fc2fd82fb04462c140b341bf810602e428784f10b86008440a81610b9231f448b8053037d017604180b90a1e13c42e18021102a05842e48c7d122e014c1b1845306b60d7c41782030bf60be41a08039189a017416b86e880bb2aa44d08aad155e017454a40538072063c0a2805319dd080e01081bf86b60d040418917007202e428784f106c60d7c055804f00ee0a7c041847108f9059e09f81190eaa059a05cc35f0171069630f834109562bfc08040b986c6020c05c81cb06020d6c05c8ab5105e00840d38083039605642228a1905ea13a444a40b9922e02ac02780b90106069418082850f520c0c170809c834b20bc01080b906b602ac48b8a3f156a1114041804f09e206942b48b0309fe027417785d70a5609a42f58191058a226408841a5947e2ad422288190c3e06fc0d28cc303210696271859f034906fe423881d0bc221120d2c99f0d6226720c8c1a5032106ee4d184d902b106464c681ad14dd02e627681911606020c238847308ce114c48b8039004220bc05c80ab009e111455a8a3f09c2090c476830315be063c67941b5868200e4626807704822d7a0d2c1ab037e25f20c8c021010611cc1a08021105e2bec2228ab5018e28fa077c39d01dd059e4d08aad16462a520b0c4e10519056655589a3152e34045584155955210dc556414d9436263450f8d01150d04ae546898d15ea255a089c08306c602a40ba8507168a026c3c080f704e503d603a80c70cba))))) (q (q (q (ReplayFast.packedGroup 6 0x21c03a800903a61a646a683ef13ed002e10486eb0016251a009c1d3002500a62678b968017198c02480ad06c20d741048029030a002c1308a29140e01fc0d784cf07521a8c35386a50c822b1c2c181f504d205d2014c20906ba28b4005c66306c2082413084d506ba002c01484f303521a8c59b800b04120dec13084d5038228a4519859717e2281a014c361005204ec104800b06ba31e424f832104c20fdc1c186a30d4e2cdc32b86b9036609cc503402986ba127c014400b8016198a046ccb7140d002e1b0800b06ba0824130808d0c6220e4046c209138100a61048a070366192c0be400b8092082402d8cd300da0d74005848b0e6e33b468685fd005205e40b18231011a28a410482610126122c1d486a3166e281c26781b715ba2e5c2298a230a2630d2046c465076e07245ef820d09720992014c00b06ba00a4104817f04c2012402d8d0d0916281c04681d315c2106c285402986ba08244fd400b86ba012424f8209001606cc514836b0276127c104832104c21e1435186a7166e195c35c82730481002e02d8261036605f40de817f00521e1400586a711763532014c2091451002e3c286a1041209842e3802906660f94005417d8412299c0be8a0683670824518417d8412075c13081af06d60c841d481b30b2a34c4351817d04e22cdc2a18bf084e72b745f8854307c23144099827188c631ca0d4c37b0352070455a838683532a741c28aa2826304c40d4890e84c31bac130426983a61c54570426184c2082451742658a76173c5ae426186c6198a0baca2d02ea28aa12ec36b0fe5090e0e9817284830824503423b83a6322210ec4330f6e0e1a104c20906f60bfa10dcb3f18a108261bd8021041232fc4a9420986be0dec0108cbf1a22294a102ccc10da5071e0e388a280c715b403142038a5a2c220b7c3850d4618a40b741b189a206c20eec4290e0e33120e6c021139d0706289803e837f166c317862d16921acc1a68ce48377008c0dac537027106b6628897a8097070c0258084834f14940108522809718bc0258626834b060460c41918e7e100a0c7c32b08f209920c4c0d5031104ae0ec83ad025505ae0ec837909a206b440886f30c6a05aa0b7c4cf0006353a031c56b065d00fe01f818f00c628ba049c1c1035e29b2031c09306c2018a025cac70d7218cc02540938322024c0c7803f085a05bc4b34191807e289c0c7c06306c20fca0c4c19311d105de26686be822f0dbc1a74063807e018c08b8a2e82d70004572411781262bac5238063807e018c08b8a2882b3275c3e78a70822f024c1f181170852018c01f8369070a1a8c220870d180e281a0a0c09f185e276a031c1170066018c4e38a0d07ee1f3a031c063022f00fc513811705fd04fe267807f0a4d045e01f8117144d04ae0f38864822f29040b58033022e00fc049812b138a050450d81c9027e291461781e714161ee4524413f86ee0f8c183813e828327141f1830700f60ddc6118a49185e291409fc459027d04ae0ac89d10282278461789e306ea04aa0a0c45f006a06040a089d482b30f8c03d837702ee30bc4fe867302b22a0a0bbc0e119fe110421388e682d700cc049816b13be1cbc553416b918e024c01989c5009a08ec505415988be0c1c605412b87c60c1c4e8845f0255045e0ac816b0066045c049817712b610b41cf417782d6045c031c063012505660b5811702b2024a0b5c117012600fc0bb8993070a1a8c214836912f60f8c0b54177822e024c01f8c95145105661b4803111e5045e01f83f3144d00fe0bb835d06b200fc5288117015e024c214815882ef012408b400380060024662403f86ba00fa0bac185197a310a01fc117007e01220b5cc0708821c3201fc0af012a02bc0b58117012600fc1ac896c807f02ac21483eb066a0da41c286a70d422b1c34d817303a6081c19a8bff0a8e00ec0fa817b1aaa11045768841007e051c1944095866a015401d809482d7024c0b5811682e730842098ae082df0da439a838282d70da434a4113830a044a0b3c52f08ed045e1ae8117015d056622083351165045e1ac8159066a024c220811682b30d640498159195e2904213844111c60ed4463415981261104520842702b10586227815e82b30e9446c4155857e07720a6c3e3084e166c1fc4143982e2c9209fcc0b141504ae60589d4822f290421388b2812b16cc1958bfb0651024e52c8a43012a024c08b894d051e0d841fb4117813e045a049c09314ad025652c80951486024c0958a570c3228aa095c7f1025502560578095148504f60e1818118490256024833506b20252095c99500662572049ca590126290c08bc9c9196e283a07fc1d912a9025622083f71165024e0198a2b06ba290c04980ab006602bc1908a93132a30bc07f4093815e02ac521803b00920cf42d681768097070c26681d906f2136c0498ae509f221bc04a8ca309ee05ac63a804b05b60872089c1f517621982059c0b31649040622985b681ff31e455187f314e902f610480bc81eb23843df40ef919223342ee88ca81bf222c14388748173222c2f688ca8043008446740b7807605ca054c49f0dd1006600c80ee810708d43fc403d807a312203ac4cf027901762d0840e80a702dc1dc403d86b6237403a882f0042014c01e805d0bee16c4287808316d60a34281844f015200e44de82fa8153) (ReplayFast.packedGroup 6 0x39a134c967005a09a20b5c59f02d60d446648a0684e309940db420b86a2062410581b6843b0e643e4420b805a1e6c07f41e583ca1ccc1ca874083cb0e5c39840278212009a0c1c6af0b36168a0bbccf9041500162b58004822f0c2408b4027804e3072095c37119ed01b6288802080ab0dbc349404b899a079201ac8a9094a22b2018cb9b0281002e138821d001601b40bb8031006a012c28c84f300aa0e8c095405586f20152025c16b141900c6018802f04d21bc4495892f00962942018c9fb122a244c5018031009505de4b0806d12ce09041d1800b04e20874279817712e61464095406d86a209c2005c00b006a3484036403582d627e2005c271048225844b8835112ce0e8c01a830f0d0a1a445c189690016060c49d400b92e2259c01a8c8d08fe002a138c21d015605640db8b8d01fd09a648f891b009628ba10ec21d06a6099601681bd0382012c0c4835b02e619ec07f42618b3e2ed212ec3550041090e38c83970e21090610e824102b2271c0528637129509064b6821d86c20552108c21d042205fc40283d1171d08464a383a70421087631b8940843732d40734211928205dc4a8415586a606da001c00302a9043e001810e841b000c34041038006040a0ffc00303fd08260018cd683bb000c50d41cd800626aa0e2c003149107060018922837b000c49341b7800625aa0d9c00312fd06c60018928835b000c56041a9800629aa0c4c003148d061600189a48303000c55b417d8006269a0bcc003157d05d60018a4282e7000c513416f80062ae20b1c003149505660018a408283000c55e413180062912089c003150103fe0018a0a81d7000c4cd40e780062522056c00314d102ae00189fc8127000c531408d800625e2031c0031351012600189c4806f075c089400b88ba060430d83128007000c005804906f600dc01084890c521a8c1c3843306be294a024c37b000600dc01080ac8017000c024837b001600dc010809f12e90126001837b006e01240e64003997e018c0058049000605044e0406d82d6284202ac1b1140d01262638363006f00dc1bd8049006627341b68c2d009300dc0018a2e806f00dc024837b01020fca024c0370092015400180631462000c01684870d6a215c313862914520d1c1b48ad50d4628ac1c3863f084a28cc2e5864317b6046c5cf833280c7000c3d2405580062702024c03706da202c01b836d000e000c503403786f6018c04681310066002c0248055185e0cec196847f012601b401b843301ce02ac4e740e78092002c19d8055065a11fc1d583b3185e0db41c186a70d4a1ae434f80ff01ce06240754093938e024c5294131801605642198131013e000c190800b132230bc19d899917fe0dac637847f0d4e1ae40d64141813e259a098c00b0866000c490813100aa30bc19d832d08fe058c0a0836b18de1a9c35c8c5100061204005416380060db43e783830d4e1ae407f8a7682b3000c514408d86f60234019806302b2087410841598f2a271a098c32100060562046c00b0006259c04f8003011903ee1d28bbe81d70e8c1ef408d9382000c046406d86f61ef4036406386c2018a073cae7140902b60018a308157002c4df81d70dfe34c44e5847f0676322a049c1d91a61018e001806312cd01b6001896680c70dec1f94005876e169c17c86110c1e105c055400380061ad403640038006018c1bd800b0042001404f897280db018c1bd800300420d64528406381261ad4031809303860d641698a4c80c7018c35a809280c7024c0e18a9f070e002c001806d009200141ac842500aa0cd419583bd00c6017c67182310126027c6178439149e29542e581c517b627fc1998cef01f635540888253141a11b43cc40ab892e2b82049c0ad06f6002c0248005013e000c036835905b202ac19a83870d4a1a7c049844112de258c38284cf03b902b61bd800b0092001404f8003004201b41ac82d9015630bc19a8907121626c41c386a30d4a2cdc34f80ad135e11044c0836911661c1c0d78c6907022fc43c681a71052115c22a83e70bb607441368528815b027c02a833506560ecc0318ce3077a33bc6aa80d507be0e8463b845315ba2602055c00b0006012461785b308fe001404f835905b225c44b0818108b612a41c3409380aa0cd419583b300c6338c1de8cef1926355203ac1250eca352a009cc4d089a0322001c35900060122004c1810261000e001835b14a20d6c001800914c210cc1c386a31022284a004c35b00160d7416c85b308fe000c4dd836b130a0e1a001c003000b0dec1ae80aa8007002c04f800500060dac42580131589000e0058335000a027c004800300ea09745064075800a002c19a809f0012294c001c013099a0974507842900062152009ca1502de296a004cbff08fe00244d989810eda086c637400997fe11fc6a083830d4e1a8435c869b0012133462884f70486260a004c3830d421a6c3518657130e26dc03f84cf198a004c0b9400580120c2c002800906d601d41fd8a5280eb00241b5835d12e900261ae800900ea070c4b1407580122f9400483830d4618a42c7835d12c500261ae837b0156002c1ae85b308fe002403a825d01d501d626781af12ea314436c8b370f9a13741f6896c8013133c0d7807f00160d742d9847f00aa0e0c35186a70c522cdc32b86b909ba31444ba885501ce)) (q (ReplayFast.packedGroup 6 0x25e00383590092110401d8031001a008404a804d00a60f24116822500260cf41238581167214ac296854d093200fc25f85f90a1604e402882e500f9014e038806f0025013611680d1036a0efa009c22f045a08ac11286cd0076004c18f4031800e0d640068359009200c40938bd7006201243668127009a08b404f805300720d6c1ac803b009e033406883bd1a2e04bc24c809700e60c5c05280a701e2023c0c38130814f029c2468110814f08bc1158267054a30aa052c22d09320124093809f044a173c14a8421034e180c2c880a704ae14ac10a826305420292053c2570036074413182a5014b023c0c381ad00c62f64089409781960334117822b044a00ec18f81531899013601c82250076160459c852d08ea172c18f8421066a181c14a4031807200ec018804d08fa01c423a831e809b00c41ad8049007208b4112803b009e091c2c08b390a5e14b423a831f007e0cd406e85f9077e142c06980730f0100c61ac803b088200c4068809680630d64220804d06b600ec018831f00e20f24024804f019e027427f803e80630d640248441009a0d7401c822d044a00ec0278317028a01dc0188b33019602742a384ff015101361ad804906ba00e41ac804d024202d424680f10232101c14d8611034e00fa026c35b06ba00e4115822506b2013417d81d10fc20454001803f034e1564308404d86b601241ae8039045a08ac1ac803b009e01340478111014a09ac2c6803f034e184414b80a7062e031403b80cb0cd600c4582838a818b01bc0a28232814b0d741ad8049009e023c05280c900760c5c06240a5857e029416340c582a205240628076819300e41ac803b063e00c419a8073030e113c0ae40a5879e181401f404d86ba08bc115822506b20124366803b0222013404782b9014e0c5c05240a780720d6401d831f00620cd40398161030d01361ae803906b60d6402486cd0076013c047803f034e184415580a7063e01cc3c08031066a27a40c34031809201340188062814f08bc115822506ca02960a3814f0192313204bc0c90791023e4af81b68093001c024407b80f605ba045c0070042003203ec08b0586077408182cc80f701ec00389c680f701ec051894a80f7001c279800c809b028c0c040438a3a15e4265402789ae1b14187400d8092056400680270066010c02781c5031205cc266803b013e06dc026859f020e00b437680891a86114c317862702ea196456a87151a9a074c644817b01fe2d5c2b88c31015604bc12b8cfd01e5013619980b101fa0f9403e803b074a071402781b70222167c01680890c4e18ac338863b118e02fc19a85b301aa063c03b84b10f39010e01380330caa05ca013c0270616010a013c02706c606da013c6f102e50036006804d03ba06dc0e2818900f61b2c36883a502122b54348869d0d66060c0a680fb068e0f940ba842506661c545ed809f1a96170407383b316fe074c5708c37118d003602681b7013e07740738043074a2e2c36f868b001a16fc013404d83ba082402681dd03120e940df81c680f707143578188809b0774085804386b605ca01cc33d17f1003e26781b90c01002e08383a508022e12003c00b000e071400783511461003e00580070342002c00381c504c202944ba4007800e0d4404b4007812e0d5c047800f12ce001c5168039185e029a01cc25d0325001e00789670b3e001c4a38043100d001e01c800f12ce05ac5148a0703aa025c0478a2f0326001c19c8c8d06ee017c515804d0a2e0e6427e8a33086a2172026c85f0256078a01cc355012d003e04b8355011e029c04b816b009a01ec0078c2f0de228342428a36801f293c52e8a110b3e122400384cf0c5e189c1bb8b490cb218cc52b8b971806297c007803880f71bc403d419192322d2a03dc16b141a1aa4528404d812e05ac03d896d12c625cc1d184cf0d5225c419f8515185e25a4026805512de0c944bb84350b2e232c45981911155025e5e680ff06ba05cc10d81730042062426781b3185e231c0ea873d02d605640268021031201ec02a817506e623543468685169218cc3488b97012e1bdc2a58162836706cc1ae8bcc836700840c48131036605ca0b5c36102d506ce35480fe834332d44a9416b86b20d4c0b54193940e28bc2418a2482d706dc1308172825717441c9839105d61082082c1c3035e06ca048c80f084500e621e85cb13b20244210400b811e04ac120826102d6023c09582410102002c0e481e706a2167c0ec8379145200e45168697144a323423f8a0709a2314436c86e10cae18e43d181a080730d4401680390b3e14642358193067e096c2db8a0703b6285c0af8105025e2eda0f3c08f0256099412041c9811e04ac120859f0c6e07245da894683930d6c0b5c08f02560904040816b04c209a20b5c08f02560904040820a825704ac1b1816b02560294279808f03ce04ac1f5820d031203fc1d281af04e209cc1d681731012072460681dc84e70d74095427181fe06240558b7b04230d740b9416b89e6023c0f3812b07d618dc0738951128605ac0ec84cd035e08441d283ad128e21944048d0b0392253c4a286bb0b36219a108c63706a2039a0b5c63701ce0d44108412b87d613cc04781e704e60764138816b06a2258c1d68ccb12ce09d44b488d50d1a216c35c833f025625c213ac33910b509ce31b893b02d6) (ReplayFast.packedGroup 6 0x17e07386f106a2251a02ac7c11142329c42740538b960d9a028c8030ffe1774400404d814200fe1ab8048807b00ac1d184350d5500e626781a3180a095c097848d19de057a017c26d03a1001e00389588047001c08e4019800e047a009c0071279003600389c0800b012401981728007001c00640018092027c0008039026206dc0028003009200641ad8359009e062407f81ff020e003c5c28d43074a058c313862b02ea172c56a869f0e2a02745eb842103a60ecc21283dd191100161ac815880070d640ac835b06b20624082800302ae06dc5c080fe800700041ad8019005e06c40248039034e0014001801306b21b3401d804f024633bc01e8441078a0c5c01185f909f617cc2e48849047e32ac0bb4023862e33bc01c835b00461e045e0824703a20ae4155861080473184677803906b600ec0118d17016e04d4118803f048e17fc2ba853b0b220c5c131815a807f345c1ad83171092074417c855a807b0124027812319de069c2e58d4d024a01d45ed807117d20f0c5f186070c1614d407b8d1304cd00be002800300920064000803906b6004c1ac803b009e00bc01f85cb052a140c29b8d170ffa01d405d403583fe04140e6403184d601f2017c35b007e01241ac8005088e00641a580010d9a004c0278ce319de0d6c01d8317005e04dc687849302be34540ae402f80921b340008019000a0c5c1ac84470696004c0278ce319de000c01c82950b9e00bc29783c317ae01d441f80b701361412017c03906b600ec2bd85b9082208fc05b844f19fa07445e0400580760c7c00180490032000401c80130d9a013c00281a7005e06c4018809d007a142c1e286e30b9204b463084688063000400c8049002600e4001803b063e00140d8802f009e00c436681e119de0e9401a87e4805f012401d831f009e12bc58a8cf500ed001602780310d9a00ec2e1881519de01dc67a80a88007012400c800100720d6c00983590d9a00ec02785470b660cd4669805f09220c7c018802f04f633bc1188077159e091401f83b708d2173c1b38447053e00142c681d10232000a017c4910092013c0d3849709f602740178417088100be0248cd3009e01346778077159e18442c98189036e041c017404d8092013c09482e105ce339c5a383290b2605240a3800301f206240db802f838632c426f4019800e0d640064001800e00bc00c8359009200ec0068001063e013404d84ac809b001c01d800100920d64006802106ba128c0e7831f005e0064366804f0062026c026850b0a0e02542a38c7119da017c0d38417182a2fcc05e824b0dc901360038049007600641ac800d0002026c027831f006200840b3835d0946073c00983c30596014c0288440806300ec364854f08fa01da000c3590032012419e8335006204940004031800e01241ac833d002600640068021013e128c0e78335013601c401882230002013405e864f00a5013659c85810a5e0f0c5d18607033d00c6003804906b2004c0068021013e128c0e783350076013c018804c80a7014c38f883d07b220c2029c0530e3a0f4c41b4053879a0f2c391404d811e04443b58769079a0f2c3878d370ee100be003801906b20124006804d067a0cd400084190836172c04f8007001a00840e784a3005e058c21a8158805f20ec41983cd07961c8457f88428003001c00680210092027c0c480ff0156133c03f8001034a04c2000c001005e0614075805502f90136003804906b200340108013013e073c251804d012a0f140038359088200340108053007e17e41654053956a20a2026c0070092006401d8359001a15a4366809b0042027c0e7831f05de004c02781250836172c5888547009a01dc56f80db022209140014051807a33d4582404d831a12bc01e4019800e0d64006801306b200ec024804f0042027404f81cf03be128c00c831f067a0cd40188bd7088200fc0e984ff08160142018cbe303760f0a00cc049013e00840e784a3009e02740ef844d062e0124027803b004600c4010801306b21b3403b804d0df200645f18bd7007d0066024804f013a0a4428984b709fe111c56f842100322ad42058847108620742f28178809b0124027809d03a6027c0108167009a13f427f809115960144220840a80a305040be83b101590136024804f013a00842e18be90496094c01f805117ad00c6024804f013a077c148802100261b3401d806f00e60c7c25e8031032a09240b3804d007e0124027809d06b22f5c01d831f00260d64028c02102ce0124027880f0a02112c1b38bf3053e111a026c049009e0274009835909fa01344078bd6809b110405e40318462066425d85c28027001c1ac8049007608b4018800d009a049c0098073063e08dc5eb4013800e025c024809f06b200340108031039e128c029822d0076004c2268051011e04444314013800e01240188359001a004c19e80531aaa025c026809f0042049c0e784a3045e0894366822b045a1d4c0e9803b009e2f5c06680d113d204bc03180870092027c09380f901e2023a031c063039a1ab40464087810e18bc5638659012606b462781a881273004089813d0125025e003804906b200340268127006208b4112803b012e004c19e85810a5a04e40688bd6812f00ec3f18073063d0136024803106b2014c116822500760254220804d0792025c3f18b870331))) (q (q (ReplayFast.packedGroup 6 0x292018c0310189032605280bc814302940504031819201540b5863d0bb6000c5e28021000217442e78033006227b2064c16b00aa176c0628447084103160b580550006015401080bd8066028601780a08177093458c404587260e441c6804480ab0e4c1c6839111660d541c98391005e02ec02a806785e2009a02ac04d06aa074401783930bb602f402a88a101f2093458c829901e61f540338882817b01341aa81d1005e0e4c2ed85df004e093431e8b19194e0a643eb80f30f86019c44240bb909e21042f685df103e18f442840b9849a0c0a05bc16b002d02d6696801a815f05ac53940ad886a05ac2178a4c81570d4401c8a30815305ac07c855c814f05ac00140a582d6022a051c363006502860b58175036e350c0ac409f806603a2048c49d012211ec262409d809a017204dc39701d1025e28c80e8811b0024074407780ba03a2034c3cf0a7a23e402b405d86a200244b34037805e2ed2004c05d12c601a44b886cf12e6097401c896f12c625d4472896d00d225c436789730056002401b8961035625945e780d7074e2bbc0f28621085e1a1c4bb83130a360402034c05912ea258c01c896f11ca0d4c4b6403984c2025a01ac3530072013401a80f906a22404363891c80730d441d383a5126900d60088227043e0d4413c8039009a00d41d380db002e035c38987391222242201cc351009a00441ca821f044e09e406d86d7006b087c113827901b624d43ac80d70db500ce0268033042100be01a804d07a206bc07f4027871a0e4c013801100ee00ec1c8835306aa01341a888b311161fb43e8823903e205fc415803911960114034879d005e22fc33f86690a420adc43a406987ea28a45da896c807320ac3e8809f054e1e74079806710f9009e1c8838d06a60e4c1aa8011009a0d44013803b0071011605c88b28073074c0bd88b311161f441688039119600d436e81f50cbe18a434385c512ce0c344b640398dba074c0bd809d006a20ac0fa82a70426197c330887d10ea18a42c181fd04de08d42e2806505ee240c022402787220e341a9839306aa004402683511166222c42f803903da02742c9817b011a2324013809b0b8a18ac2c183db00d1026e4bb896d12ea067c213896e804f1b7404d897312ce25b41d1802681371714317862b1692160c623806907aa28ba046c85f02f6026c046850500e6230c46684f5147a2ddc4ba409d8bde179c464808d119900e6445885f059e22cc01c88c90136230c2b2816d03da20ac0e788cb0172222c09d814b10ea037c0fd82350a421994333866f0cfa086201cc8cb1166217c445856f03da20ac04e8171014200e40a786830145028642f81ed1056062c0e7409d8ade232c44580a1093e028c36a809c814704ec0a5853910e90286030824f0139027e15e8118813712cc04d409d8e660f6c464407790be01dc445409b82e209440304097836e055400b409583ae06bc0fb406180c20672049c061032d00e6030819a802700e4009404f809e004a048c6f50acd023e10e80f4800f145c003408d8be2154a01ec03d01e5021e01e8332802300440094059866e0162041c59f036d01fe0e9805680a700ac2e288d30c4e18ac34885830645001e029800680fb1c5400340759a96001a039cbff000d01be6108006806700cc003406b95c2001a02dccc1000d0166641800680af0274003404f809e001a01ec125000d00ee04d80068073027c003400f82b203fc0078188802f001c0508016803f04cc0414017800e005c051801301ae036408881570485005e003800107222f6c1c68125002e016c570820517fd005e1c8800701460d4c1ab835501b2004c0928d4b17c6351c07b8119054a00d41c6803a8003000400b801f000e00e41c68bfe8073001c280839117b5007e0008351000e097400f808100722f8c6a3800106a6046401a812501ee0a94051838d01b2004c01dc0d70e3500e600380010722352a00fc00700020d4c0518013003e352c06c83ad06ae0e2436b8966803f001c00083530146004c03783b317c6351c00f810d12ee25b401e8966803f001c00b812501ee351c03e81e100020d4c037826705d20c041ab873f17b625dc4b68967071e0e8c46f4017800e049404e801d1a8e0004050805700b2007c00b8cd515c20d4c12e857704020e441c9838d0256141c2828d4b00e603942ab83c30a6e126464e84a3105500d61e881c3040d0006003825d006605cc1ac800704ba00cc0b9835d036e001c03a825d024a15dc10080810cb6074c0f0806b015e001c0408035006605cc01d80010736062407f813102b2133c5dc8b0d0156077418283af08d2083c5c28ad9007101ae003825d00ea00cc0b9806b0aa20004057406b800e049432d807504ba00cc0b986f917c6351c07b807d00d62f6c22385130c1e1bec08c407d85522f0a035c00700ea097401981730df22f8c6a3812501ee196c01a81df082a155c27f850100fa1304264831b063a11bc226806b017901f619e831501b202f202eccb912d1012603081cf01c2066c500805d0fb500fe65d84888023028c003400d83860042003c04906a2003401f800706160e9c0c8800c80ef07bc3f64053887a014a039c12511b62f6a038c35500050066061801880c73334592405f97161a3c37e8b248027039c00980a11276017c031406f824a24b2031c3531295) (ReplayFast.packedGroup 6 0xfc00140018026133400f8073091e01bc0108b25001a1adc31784530b262b1c013802902f6074c021806b00160bbc17080010c25000e00984d5006600d40118013000602cc59280370c5e013c563804b00a200ea01ac03500a6011c051803880a7004c26a803300b20dbc046859f00a5016600980570286000a02bc01309aa00ca007c0a300ed0006000800f16b50156055800080a3003c04a40118022000200bc16b002e0002003c0070001010e0218000809f0164000400b80163052026c3950001000e0b580031325012e0b58003153901260018a2a808f05ac526404580062a82002c003000a28ca020c003152900f60028003152d00ee00180ae806f05ac0018a9a806b05ac0018a288063000c518402f800628b2016c00312f500a600781f6804f003c0fc402580062892011c16b00062a42010c51d0001007e19b8000803b000c4ca401b8006264200cc0031331005621e80008013000c0b580010012264a009c013002a00dc0018a2e802b000c000804d0012265a005c0350001000e1a88001801605ac04081590106041c01680890c5618ec00a800300022db4199400182d60004064401582d6032404080010221000e0b580c9002a0ccc000c00100050056007800502d602040648c970106013c0ac8107005a02243138ad500fa18bc563805703a607cc11e81bd0382058c03c840901620f940768b9f008e0b5400c86470c92185c380816902ca085c00a80030b961c0a007c16b00ce003c0ba8159014a00cc04181b7170a189c56a807d0c5a1acc315863b0c5e19640168107031206f4053800113da0ccc07f81d3074a0f9405886e716fa30041ff80c1017e030c00f400f814a003c01981b6801f05ac5cd81588017028c0db400582d6001400d85db001e002a00dc16b000a002c2ed80a50b79003e1aa85bc800b0014009802702d600bc01981b70312056407f84cf0c01001600985db0016003c15a82af05660a74002801d0042006c2aa8391072600bc07984210506009458e8b6500d1006e619801b080a015a010c16b00160acc1578013001e176c2c586bd016900760b5800500160acc15780130bb6003c58c80bb049200bc00d85550b72162c010400585e2004c002835d01d202840438098802705ac12e8070801f007412e801d0026008c026800b001e14540e7802f004e0ad43b7400f803a003c0098351009a00bc0244023803a09740118013009a073a011c023005e097400e40238046009c009402382d6004c026802302ad00960b585db001616e42c583930042152405c40238bb6002c14e80f9004602ec07940238016004c14e80f9007a1d7c010c39107260a0a009c01d00aa003e0b58013002206dc010800e803b007400880a6803b05ac0018355071a008c00e85db0a3e1252011c0230bb60d44005801d07260e3468380270a7e02ec05c809105be01aa011c16b0016176c101401d8016176c00e85d303d2016c11482210126013a00ec17b004600740058055009a00941aa802f07220e4c420881f0bce2142012c4ef039d008e0098011004900762ed82f1049214fc58c80930131002e005802304920bc42ed853f06022c641818099003a024c0148363012e1e9a014c0290bb6008c005824905e22c6404c840502f600cc01780e903f20d4432f866100ae18a459b8583008200c412c80650056265a018c16b164a012c5cb899300560192014c5db0046002c12482f116320264181801d080a1af4036803301d2145428484b3096a03ba012c16b014203a40db804f010e01ec02b8083020e08ea011c16b004e002c0bd8023010202840748159020e020c027808700fe3222011c0a3004e06da00ec22904420182005c16b0062007400881590016165c0458188801705ac0088159002606dc02780a1010e015c04c82f305ea176c08781070106102401185ef0015008e0b588fd10a61f143ec8111054a038c44380230c8a19dc12f88c50b0a175447f401d80aa011400e80b7013d007604f804d05e200ec04c80310bb601442ec809b00ba00ec02885db0bb20bc404c8031005200ec04f85db00a20c04012853d00ae00742ec804d0062072c5b282dd055a02a4047405d8076027c01280510bb6176429f80310a3214f40358567072a02f2028c25d004900a65008050804b027c02682f10076026402e8029007602b41788099013e05ac0128351141a29345288a290d9e31b4527862700b21a443e54029807600bc1788099013e031404e8025010a18bc5a48a0f00522962062c03b05e2026404f804d00ba00ec01782f10132027c1a88025010a18ac34480c5171628ba062c42b07c6165c1fe40ad8bb6176404f804d05e200ec04c8031018a026e1cc809b015a031a062c16b0bb617640188443017b02b412a409f85e200ec02a809982d6013c0098011036e056404180571872074c578403b807600440098087014100ee0b585db0076150401d809f00620264077409f82d6176c20c8391088902661ca80548077176c58c824b0062027c06b803b017a1d14393874303d61774390874701321d0205ec03b017a1d3439585e30e961d4404c81eb0e4902f62ef85e90e921ca43a7809903d61c8a04fc09f01460e34074409f80621fbc37787e680ab028c0744031818a015405e80550062027c043c16b0236004c0ac80870106321c0db40c580aa)) (q (ReplayFast.packedGroup 3 0x4c26a803312e1001600984d5000a00cc000800300ee2c940e1862719921a440128bc7000e0122004c01309aa00cc00080130006007400d813f00590016010800500ae002404680010026000c00e801b00320f8c21384cd022e1c2c0268708801300040018013038633240128013164a189c3488bc7009100160518015000a01d403b800100262c9431381c300f2000c664805506660f5c012400587660004009803900aa01dc03180248003000c00984d50012013c0198077164a070c31586890016000402f80048017000c5c580308013004c26a80330012000c00980771a0a00ba004c0130166003a001c0570012) (q (ReplayFast.packedGroup 1 0xf2002c017000a00040098007001202cc5928041182e0112004c009000f00140018b8b0d1e189401f802b0002004c26a800715c600cc4b44007807e) (ReplayFast.packedGroup 0 0x44009800f164a18ac34488d50002003c00280031682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18210 : (runProg 6 (evenMask 217) (s18210,get4 s18210 0) p18210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5413 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7407 u16 16) u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2355 u38 38),Z3303⟩,⟨⟨Z247,(R Z5671 u36 36),Z247,Z247⟩,⟨Z1510,(R Z7608 u85 85),Z1510,Z1510⟩,Z2600,Z3619⟩,⟨⟨Z680,(R (R Z6042 u16 16) u80 80),Z680,Z680⟩,(R (R Z1656 u80 80) u88 88),Z2850,Z3886⟩,⟨⟨(R u24 Z1002 24),(R Z6965 u85 85),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z3102 u108 108),Z5124⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5461,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1379 91),(R (R Z7440 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2432 u103 103) u109 109),Z3352⟩,⟨⟨(R u72 Z383 72),(R Z5748 u56 56),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1532,Z7759,Z1532,Z1532⟩,Z2649,Z3689⟩,⟨⟨Z761,(R (R Z6314 u16 16) u80 80),Z761,Z761⟩,Z1765,(R Z2909 u88 88),Z4959⟩,⟨⟨Z1065,Z7005,Z1065,Z1065⟩,Z2117,Z3182,(R Z5155 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z5490 u56 56),Z88,Z88⟩,⟨(R u91 Z1421 91),(R (R Z7462 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2483 u80 80) u108 108),Z3443⟩,⟨⟨(R u10 Z484 10),(R Z5778 u36 36),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1548,Z7812,Z1548,Z1548⟩,Z2694,Z3786⟩,⟨⟨Z906,(R (R Z6779 u16 16) u80 80),Z906,Z906⟩,(R Z1865 u108 108),(R u57 Z2950 57),(R Z5038 u56 56)⟩,⟨⟨(R u24 Z1110 24),(R (R Z7072 u16 16) u80 80),(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R Z2219 u108 108),Z3211,(R Z5188 u56 56)⟩⟩,⟨⟨⟨Z141,(R Z5548 u36 36),Z141,Z141⟩,⟨Z1477,(R (R Z7486 u16 16) u80 80),Z1477,Z1477⟩,Z2563,Z3547⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z5813 u56 56),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,(R u91 Z1585 91),(R u102 Z2791 102),Z3825⟩,⟨⟨Z934,(R (R Z6932 u16 16) u80 80),Z934,Z934⟩,(R u102 (R u101 Z1940 101) 102),(R u57 (R u27 Z3003 27) 57),Z5089⟩,⟨⟨Z1194,Z7148,Z1194,Z1194⟩,(R u44 (R Z2249 u36 36) 44),Z3268,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5422,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1329,(R (R (R Z7414 u16 16) u80 80) u85 85),Z1329,Z1329⟩,Z2382,Z3308⟩,⟨⟨(R Z272 u38 38),(R Z5710 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1514,Z7693,Z1514,Z1514⟩,Z2623,Z3635⟩,⟨⟨(R u10 Z690 10),Z6078,(R u10 Z690 10),(R u10 Z690 10)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2857 u103 103),(R (R Z4573 u36 36) u56 56)⟩,⟨⟨Z1018,(R Z6970 u85 85),Z1018,Z1018⟩,(R u102 Z2048 102),(R u57 Z3118 57),Z5131⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5466 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1387 91),(R (R Z7447 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2437,Z3373⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5756 u36 36),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1536,Z7772,Z1536,Z1536⟩,(R (R Z2670 u36 36) u56 56),Z3696⟩,⟨⟨Z770,(R (R Z6320 u16 16) u80 80),Z770,Z770⟩,Z1811,(R u57 Z2929 57),Z4976⟩,⟨⟨(R u24 Z1096 24),Z7012,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u10 Z2135 10),Z3193,Z5172⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5494,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1425 91),(R (R Z7466 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2490 57),Z3467⟩,⟨⟨(R u91 Z546 91),(R (R Z5783 u36 36) u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1552,Z7839,Z1552,Z1552⟩,Z2698,Z3799⟩,⟨⟨Z918,(R (R Z6785 u16 16) u80 80),Z918,Z918⟩,(R u37 Z1880 37),(R u57 Z2955 57),(R Z5051 u56 56)⟩,⟨⟨Z1138,(R (R Z7077 u16 16) u80 80),Z1138,Z1138⟩,(R u44 Z2224 44),Z3239,Z5192⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5587,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1498 u85 85),Z7541,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2577,Z3566⟩,⟨⟨Z640,Z5841,Z640,Z640⟩,(R u91 Z1592 91),(R u102 Z2795 102),Z3858⟩,⟨⟨(R u27 Z944 27),(R (R Z6937 u16 16) u80 80),(R u27 Z944 27),(R u27 Z944 27)⟩,(R u37 Z1960 37),(R u121 (R u91 Z3038 91) 121),Z5093⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R (R Z7297 u16 16) u80 80),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R u37 Z2290 37),Z3276,(R Z5376 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5434,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1354 u74 74),(R (R (R Z7419 u16 16) u80 80) u85 85),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2401,Z3313⟩,⟨⟨(R Z321 u8 8),(R Z5716 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1518,Z7735,Z1518,Z1518⟩,Z2632,Z3642⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z6234 u16 16) u80 80),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R (R Z1735 u36 36) u38 38),Z2888,(R Z4911 u36 36)⟩,⟨⟨Z1030,Z6992,Z1030,Z1030⟩,(R u102 (R u72 Z2052 72) 102),(R (R Z3155 u109 109) u117 117),Z5141⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5473,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1393 91),(R (R Z7451 u16 16) u80 80),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2443,Z3380⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5767 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1540,Z7790,Z1540,Z1540⟩,Z2680,Z3745⟩,⟨⟨(R u1 Z836 1),(R Z6418 u85 85),(R u1 Z836 1),(R u1 Z836 1)⟩,(R (R Z1817 u97 97) u103 103),(R u121 Z2934 121),(R Z5014 u36 36)⟩,⟨⟨Z1101,Z7023,Z1101,Z1101⟩,(R (R Z2169 u74 74) u108 108),Z3199,Z5177⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5505 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1429 91),(R (R Z7476 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2537 u97 97) u117 117),Z3512⟩,⟨⟨(R u91 Z558 91),(R Z5788 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u27 Z1559 27),(R u37 Z2716 37),Z3814⟩,⟨⟨Z924,(R (R Z6790 u16 16) u80 80),Z924,Z924⟩,(R u102 (R u101 Z1932 101) 102),(R u121 Z2975 121),Z5056⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z7087,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R u44 Z2230 44),Z3257,(R (R Z5273 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5604 u56 56),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1502,(R Z7588 u85 85),Z1502,Z1502⟩,Z2585,Z3575⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5850,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1606,(R Z2801 u117 117),Z3866⟩,⟨⟨(R u91 Z971 91),(R (R Z6942 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1970 37),Z3074,Z5099⟩,⟨⟨(R u24 Z1212 24),(R (R Z7303 u16 16) u80 80),(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2341,Z3291,(R Z5380 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1365 27),(R (R Z7435 u16 16) u80 80),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2418,Z3322⟩,⟨⟨(R u72 Z331 72),Z5736,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1528,Z7754,Z1528,Z1528⟩,Z2644,Z3661⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z6308 u16 16) u80 80),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1752,Z2897,(R Z4917 u56 56)⟩,⟨⟨(R Z1037 u88 88),Z6999,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u72 Z2057 72),Z3174,(R Z5151 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5479,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1399 27),(R (R Z7457 u16 16) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u44 Z2452 44),Z3390⟩,⟨⟨(R u65 Z450 65),(R Z5773 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1544,Z7806,Z1544,Z1544⟩,Z2685,Z3756⟩,⟨⟨(R Z878 u85 85),Z6606,(R Z878 u85 85),(R Z878 u85 85)⟩,Z1851,(R u121 Z2944 121),Z5022⟩,⟨⟨Z1105,Z7033,Z1105,Z1105⟩,Z2209,Z3205,Z5181⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5532 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1450,(R (R Z7480 u16 16) u80 80),Z1450,Z1450⟩,Z2553,Z3524⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z5798 u56 56),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,(R u27 Z1571 27),Z2771,Z3820⟩,⟨⟨Z930,(R (R Z6886 u16 16) u80 80),Z930,Z930⟩,(R u102 (R u101 Z1936 101) 102),(R u121 Z2979 121),Z5082⟩,⟨⟨(R u24 Z1158 24),Z7131,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u44 Z2239 44),Z3262,Z5310⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5616 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1506,(R Z7601 u85 85),Z1506,Z1506⟩,Z2590,Z3613⟩,⟨⟨Z671,(R Z5857 u56 56),Z671,Z671⟩,Z1645,(R Z2830 u56 56),Z3875⟩,⟨⟨Z985,Z6951,Z985,Z985⟩,(R u37 Z1974 37),Z3096,Z5116⟩,⟨⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R (R Z7398 u16 16) u80 80) u85 85),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,(R Z2350 u38 38),Z3295,Z5401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5414 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7408 u16 16) u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2367,Z3304⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z5703 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1511,(R Z7610 u85 85),Z1511,Z1511⟩,Z2616,Z3620⟩,⟨⟨Z681,(R (R Z6043 u16 16) u80 80),Z681,Z681⟩,(R (R Z1657 u80 80) u88 88),(R (R Z2853 u103 103) u117 117),Z4187⟩,⟨⟨Z1005,(R Z6966 u85 85),Z1005,Z1005⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z3103 u108 108),Z5125⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5462,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z1380 91),(R (R Z7443 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2434 u103 103) u109 109),Z3353⟩,⟨⟨(R u72 Z386 72),Z5750,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1533,Z7761,Z1533,Z1533⟩,Z2651,Z3690⟩,⟨⟨Z764,(R (R Z6317 u16 16) u80 80),Z764,Z764⟩,(R Z1787 u36 36),(R Z2910 u88 88),Z4963⟩,⟨⟨Z1066,Z7008,Z1066,Z1066⟩,(R u44 Z2128 44),Z3184,(R Z5156 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5491,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1422 91),(R (R Z7463 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2484 u80 80) u108 108),Z3446⟩,⟨⟨(R u27 Z518 27),(R (R Z5779 u36 36) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1549,Z7814,Z1549,Z1549⟩,Z2695,Z3789⟩,⟨⟨Z910,(R (R (R Z6780 u16 16) u80 80) u85 85),Z910,Z910⟩,Z1867,(R u57 Z2951 57),Z5039⟩,⟨⟨(R u24 Z1111 24),(R (R Z7073 u16 16) u80 80),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R Z2220 u108 108),Z3234,(R Z5189 u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5550 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1483,(R Z7493 u85 85),Z1483,Z1483⟩,Z2565,Z3550⟩,⟨⟨Z618,(R Z5819 u56 56),Z618,Z618⟩,(R u91 Z1586 91),Z2792,Z3830⟩,⟨⟨Z935,(R (R (R Z6933 u16 16) u80 80) u85 85),Z935,Z935⟩,(R u102 (R u101 Z1941 101) 102),(R u57 (R u27 Z3012 27) 57),Z5090⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z7150,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R u37 Z2278 37),Z3270,Z5372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5427 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1344,(R (R (R Z7415 u16 16) u80 80) u85 85),Z1344,Z1344⟩,Z2388,Z3310⟩,⟨⟨(R u72 Z287 72),(R (R Z5713 u36 36) u56 56),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1515,Z7699,Z1515,Z1515⟩,Z2626,Z3637⟩,⟨⟨Z691,Z6079,Z691,Z691⟩,Z1712,(R (R Z2858 u103 103) u117 117),(R Z4657 u56 56)⟩,⟨⟨Z1019,Z6982,Z1019,Z1019⟩,(R u102 Z2049 102),(R u121 Z3132 121),(R Z5134 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5469 u36 36) u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1388 91),(R (R Z7448 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2438,Z3375⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z5757 u36 36) u56 56),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1537,Z7775,Z1537,Z1537⟩,(R (R Z2673 u36 36) u56 56),Z3726⟩,⟨⟨(R Z771 u80 80),(R (R Z6325 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1813 u97 97) u103 103),(R u121 Z2931 121),Z4977⟩,⟨⟨(R u24 Z1097 24),Z7013,(R u24 Z1097 24),(R u24 Z1097 24)⟩,(R Z2164 u108 108),Z3195,(R Z5174 u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5496,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1426 91),(R (R Z7467 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2516 121),Z3491⟩,⟨⟨(R u91 Z548 91),(R (R Z5784 u36 36) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1553,Z2699,Z3810⟩,⟨⟨Z920,(R (R Z6787 u16 16) u80 80),Z920,Z920⟩,(R u37 Z1881 37),(R u57 Z2956 57),(R Z5052 u56 56)⟩,⟨⟨Z1139,(R (R Z7078 u16 16) u80 80),Z1139,Z1139⟩,(R u44 Z2226 44),Z3245,Z5214⟩⟩,⟨⟨⟨Z175,(R Z5588 u36 36),Z175,Z175⟩,⟨(R Z1499 u85 85),Z7543,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2580,Z3568⟩,⟨⟨Z642,(R Z5847 u56 56),Z642,Z642⟩,(R u91 Z1596 91),(R u102 Z2796 102),Z3859⟩,⟨⟨(R u27 Z945 27),(R (R Z6938 u16 16) u80 80),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1961 37),(R u121 (R u91 Z3040 91) 121),Z5094⟩,⟨⟨(R u24 Z1202 24),(R (R Z7298 u16 16) u80 80),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2329,Z3277,(R Z5377 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5439 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1355,(R (R (R Z7420 u16 16) u80 80) u85 85),Z1355,Z1355⟩,Z2404,Z3314⟩,⟨⟨(R Z323 u8 8),(R Z5721 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1519,Z7736,Z1519,Z1519⟩,Z2633,Z3644⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z6293 u16 16) u80 80),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,(R Z1737 u38 38),Z2890,Z4912⟩,⟨⟨Z1031,Z6995,Z1031,Z1031⟩,(R u102 (R u72 Z2053 72) 102),Z3158,(R Z5144 u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z5474,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1394,(R (R Z7452 u16 16) u80 80),Z1394,Z1394⟩,(R u44 Z2446 44),Z3382⟩,⟨⟨(R u1 Z417 1),(R (R Z5770 u36 36) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1541,Z7793,Z1541,Z1541⟩,Z2682,Z3746⟩,⟨⟨(R u1 Z842 1),Z6538,(R u1 Z842 1),(R u1 Z842 1)⟩,Z1847,(R u121 Z2939 121),(R (R Z5017 u36 36) u56 56)⟩,⟨⟨Z1102,Z7025,Z1102,Z1102⟩,Z2170,Z3200,Z5178⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1430 91),(R (R Z7477 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2541,Z3515⟩,⟨⟨Z560,Z5789,Z560,Z560⟩,(R u27 Z1560 27),(R u37 Z2720 37),Z3816⟩,⟨⟨Z925,(R (R Z6791 u16 16) u80 80),Z925,Z925⟩,(R u102 (R u101 Z1933 101) 102),(R u121 Z2976 121),Z5074⟩,⟨⟨Z1148,(R Z7097 u85 85),Z1148,Z1148⟩,(R u44 Z2233 44),Z3258,(R Z5276 u36 36)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5606,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1503,(R Z7591 u85 85),Z1503,Z1503⟩,Z2586,Z3577⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5851,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u24 Z1615 24),Z2806,Z3868⟩,⟨⟨(R u91 Z977 91),(R (R Z6943 u16 16) u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1971 37),Z3089,Z5100⟩,⟨⟨(R u24 (R Z1222 u8 8) 24),(R (R Z7304 u16 16) u80 80),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,Z2342,Z3292,(R Z5381 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5454 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1372 27),(R (R Z7436 u16 16) u80 80),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2427,Z3326⟩,⟨⟨(R u72 Z334 72),Z5737,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1529,Z7755,Z1529,Z1529⟩,Z2645,Z3663⟩,⟨⟨Z724,(R (R Z6309 u16 16) u80 80),Z724,Z724⟩,(R u102 Z1755 102),Z2899,(R Z4956 u36 36)⟩,⟨⟨(R Z1038 u88 88),Z7001,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u121 Z2093 121),Z3178,(R Z5152 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5481,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1401 27),(R (R Z7458 u16 16) u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2464,Z3415⟩,⟨⟨(R Z455 u74 74),(R Z5774 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1545,Z7807,Z1545,Z1545⟩,Z2686,Z3776⟩,⟨⟨Z883,(R (R Z6716 u16 16) u80 80),Z883,Z883⟩,Z1854,(R u121 Z2945 121),Z5026⟩,⟨⟨(R u24 Z1107 24),Z7034,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2211,Z3207,(R Z5183 u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5542 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1455,(R (R Z7481 u16 16) u80 80),Z1455,Z1455⟩,Z2554,Z3543⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5799,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,(R u27 Z1572 27),(R (R Z2776 u38 38) u56 56),Z3821⟩,⟨⟨Z931,Z6895,Z931,Z931⟩,(R u102 (R u101 Z1937 101) 102),(R u121 Z2981 121),Z5083⟩,⟨⟨Z1164,Z7135,Z1164,Z1164⟩,(R u44 Z2242 44),Z3264,Z5321⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5661,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1507,(R Z7604 u85 85),Z1507,Z1507⟩,Z2592,Z3614⟩,⟨⟨(R u10 Z676 10),(R Z5863 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,(R (R Z1653 u80 80) u88 88),Z2837,Z3879⟩,⟨⟨Z989,(R Z6961 u85 85),Z989,Z989⟩,Z2011,(R Z3099 u108 108),(R Z5117 u36 36)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7401 u16 16) u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2351 u38 38),Z3297,(R Z5404 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5415,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7409 u16 16) u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2374,Z3305⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5704 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1512,(R Z7618 u85 85),Z1512,Z1512⟩,Z2618,Z3632⟩,⟨⟨(R u10 Z688 10),Z6070,(R u10 Z688 10),(R u10 Z688 10)⟩,(R (R Z1658 u80 80) u88 88),(R (R Z2855 u103 103) u117 117),(R Z4561 u36 36)⟩,⟨⟨(R u24 Z1008 24),(R Z6968 u85 85),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),Z3105,Z5127⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1381 91),(R (R Z7444 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2435,Z3359⟩,⟨⟨(R u72 Z392 72),Z5751,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1534,Z7765,Z1534,Z1534⟩,Z2656,Z3691⟩,⟨⟨Z765,(R (R Z6318 u16 16) u80 80),Z765,Z765⟩,(R Z1788 u36 36),(R Z2911 u88 88),Z4964⟩,⟨⟨Z1067,Z7010,Z1067,Z1067⟩,(R u44 (R u10 Z2130 10) 44),Z3186,Z5159⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5492,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1423 91),(R (R Z7464 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2485 u80 80),Z3462⟩,⟨⟨(R u91 Z541 91),(R Z5780 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1550,Z7835,Z1550,Z1550⟩,Z2696,Z3794⟩,⟨⟨Z913,(R (R Z6782 u16 16) u80 80),Z913,Z913⟩,(R Z1869 u108 108),(R u57 Z2952 57),Z5040⟩,⟨⟨Z1114,(R (R Z7074 u16 16) u80 80),Z1114,Z1114⟩,(R Z2221 u108 108),Z3235,Z5190⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5555 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1494 u85 85),(R Z7498 u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2571,Z3563⟩,⟨⟨Z621,Z5820,Z621,Z621⟩,(R u91 Z1590 91),(R u102 Z2793 102),Z3833⟩,⟨⟨(R u27 Z938 27),(R (R Z6935 u16 16) u80 80),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u102 Z1957 102),(R u57 (R u27 Z3014 27) 57),Z5091⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R (R (R Z7294 u16 16) u80 80) u85 85),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u37 Z2285 37),Z3271,(R Z5373 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5431,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1348,(R (R (R Z7417 u16 16) u80 80) u85 85),Z1348,Z1348⟩,Z2389,Z3311⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R Z5714 u36 36),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1516,Z7701,Z1516,Z1516⟩,Z2627,Z3639⟩,⟨⟨Z705,Z6082,Z705,Z705⟩,(R (R Z1733 u36 36) u38 38),Z2886,(R Z4659 u56 56)⟩,⟨⟨Z1025,Z6983,Z1025,Z1025⟩,(R u102 (R u72 Z2050 72) 102),(R u121 Z3138 121),Z5136⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z5470 u36 36),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z1390 91),(R (R Z7449 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 Z2440 44),Z3376⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z5758 u36 36),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1538,Z7783,Z1538,Z1538⟩,Z2674,Z3727⟩,⟨⟨(R Z773 u80 80),(R (R Z6326 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1814 u97 97) u103 103),(R u121 Z2932 121),(R Z5008 u56 56)⟩,⟨⟨(R u24 Z1098 24),Z7015,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R (R Z2165 u74 74) u108 108),Z3197,Z5175⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5503 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1427 91),(R (R Z7474 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2523 121),Z3495⟩,⟨⟨(R u91 Z554 91),(R (R Z5785 u36 36) u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u27 Z1554 27),(R u37 Z2703 37),Z3811⟩,⟨⟨Z921,(R (R Z6788 u16 16) u80 80),Z921,Z921⟩,(R u37 Z1885 37),(R u121 Z2973 121),Z5054⟩,⟨⟨Z1140,(R (R Z7079 u16 16) u80 80),Z1140,Z1140⟩,(R u44 Z2227 44),Z3246,Z5215⟩⟩,⟨⟨⟨Z181,Z5596,Z181,Z181⟩,⟨Z1500,(R Z7578 u85 85),Z1500,Z1500⟩,Z2582,Z3570⟩,⟨⟨Z643,(R Z5848 u56 56),Z643,Z643⟩,(R u91 Z1597 91),(R u102 Z2798 102),Z3861⟩,⟨⟨(R u27 Z954 27),(R (R Z6940 u16 16) u80 80),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1962 37),(R u121 (R u91 Z3041 91) 121),Z5095⟩,⟨⟨(R u24 Z1203 24),(R (R Z7299 u16 16) u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2332,Z3280,(R (R Z5378 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5441,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1356 u74 74),(R (R (R Z7421 u16 16) u80 80) u85 85),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2414,Z3316⟩,⟨⟨(R Z324 u8 8),(R Z5734 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1520,Z7737,Z1520,Z1520⟩,Z2639,Z3645⟩,⟨⟨(R Z721 u80 80),(R (R Z6295 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u102 Z1749 102),Z2891,Z4913⟩,⟨⟨Z1035,Z6996,Z1035,Z1035⟩,(R u72 Z2055 72),Z3167,Z5145⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5477 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1395 27),(R (R Z7453 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u44 Z2447 44),Z3384⟩,⟨⟨(R u65 Z443 65),(R Z5771 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1542,Z7803,Z1542,Z1542⟩,Z2683,Z3749⟩,⟨⟨(R u65 Z859 65),Z6546,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1848,(R u121 Z2940 121),(R Z5020 u36 36)⟩,⟨⟨Z1103,Z7026,Z1103,Z1103⟩,(R u44 Z2175 44),Z3202,(R Z5179 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5507,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1446,(R (R Z7478 u16 16) u80 80),Z1446,Z1446⟩,Z2542,Z3517⟩,⟨⟨Z565,Z5793,Z565,Z565⟩,(R u27 Z1565 27),Z2753,Z3817⟩,⟨⟨Z927,(R (R Z6792 u16 16) u80 80),Z927,Z927⟩,(R u102 (R u101 Z1934 101) 102),(R u121 Z2977 121),(R Z5078 u36 36)⟩,⟨⟨(R u24 Z1151 24),(R Z7099 u85 85),(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R u44 Z2235 44),Z3259,(R Z5308 u56 56)⟩⟩,⟨⟨⟨Z187,(R (R Z5613 u36 36) u56 56),Z187,Z187⟩,⟨Z1504,(R Z7592 u85 85),Z1504,Z1504⟩,Z2587,Z3589⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5852,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u24 Z1621 24),Z2824,Z3873⟩,⟨⟨(R u91 Z980 91),(R (R Z6944 u16 16) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1972 37),Z3091,Z5108⟩,⟨⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z7305 u16 16) u80 80),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,Z2345,Z3293,(R Z5386 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5457,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1377 27),(R (R Z7438 u16 16) u80 80),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2429 u103 103) u109 109),Z3339⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z5739 u56 56),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1530,Z7757,Z1530,Z1530⟩,Z2646,Z3665⟩,⟨⟨(R Z748 u16 16),(R (R Z6310 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u102 Z1757 102),Z2902,Z4957⟩,⟨⟨(R Z1040 u88 88),Z7003,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u121 Z2106 121),Z3180,(R (R Z5153 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5485,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1402 27),(R (R Z7459 u16 16) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2469,Z3417⟩,⟨⟨(R u10 Z475 10),(R (R Z5775 u36 36) u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1546,Z7808,Z1546,Z1546⟩,Z2688,Z3780⟩,⟨⟨Z894,(R (R Z6733 u16 16) u80 80),Z894,Z894⟩,Z1860,(R u57 Z2947 57),Z5029⟩,⟨⟨(R u24 Z1108 24),(R (R Z7053 u16 16) u80 80),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2214,Z3208,Z5184⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5544 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1469,(R (R Z7483 u16 16) u80 80),Z1469,Z1469⟩,Z2557,Z3545⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5805,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u91 Z1580 91),(R (R Z2777 u38 38) u56 56),Z3823⟩,⟨⟨Z932,Z6896,Z932,Z932⟩,(R u102 (R u101 Z1938 101) 102),(R u121 Z2982 121),(R Z5084 u56 56)⟩,⟨⟨Z1174,Z7140,Z1174,Z1174⟩,(R u44 (R Z2244 u36 36) 44),Z3265,Z5366⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z5668 u36 36) u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1508,(R Z7606 u85 85),Z1508,Z1508⟩,Z2593,Z3615⟩,⟨⟨(R u10 Z678 10),(R Z5869 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,(R Z1654 u88 88),Z2839,Z3880⟩,⟨⟨(R u24 Z995 24),(R Z6962 u85 85),(R u24 Z995 24),(R u24 Z995 24)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3100,Z5120⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7403 u16 16) u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2353 u38 38),Z3299,(R Z5408 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5417,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1307,(R (R (R Z7413 u16 16) u80 80) u85 85),Z1307,Z1307⟩,(R u102 Z2375 102),Z3307⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5705,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1513,Z7688,Z1513,Z1513⟩,Z2621,Z3633⟩,⟨⟨(R u10 Z689 10),Z6077,(R u10 Z689 10),(R u10 Z689 10)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2856 u103 103) u117 117),(R Z4563 u36 36)⟩,⟨⟨Z1013,(R Z6969 u85 85),Z1013,Z1013⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u57 Z3112 57),(R Z5128 u36 36)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z5465 u36 36),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z1385 91),(R (R Z7445 u16 16) u80 80),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2436 44),Z3372⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5752,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1535,Z7770,Z1535,Z1535⟩,Z2662,Z3694⟩,⟨⟨Z768,(R (R Z6319 u16 16) u80 80),Z768,Z768⟩,Z1799,(R u57 Z2915 57),Z4972⟩,⟨⟨Z1095,Z7011,Z1095,Z1095⟩,(R u44 (R u10 Z2132 10) 44),Z3188,Z5165⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5493,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1424 91),(R (R Z7465 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2487 u80 80) u108 108),Z3463⟩,⟨⟨(R u91 Z544 91),(R Z5782 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1551,Z7836,Z1551,Z1551⟩,Z2697,Z3795⟩,⟨⟨Z916,(R (R Z6783 u16 16) u80 80),Z916,Z916⟩,(R u37 Z1879 37),(R u57 Z2953 57),Z5041⟩,⟨⟨Z1115,(R (R Z7076 u16 16) u80 80),Z1115,Z1115⟩,Z2222,Z3236,Z5191⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5557,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1495 u85 85),Z7525,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2574,Z3564⟩,⟨⟨Z628,(R Z5839 u56 56),Z628,Z628⟩,(R u91 Z1591 91),Z2794,Z3854⟩,⟨⟨(R u27 Z941 27),(R (R Z6936 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1959 37),(R u121 (R u91 Z3029 91) 121),(R Z5092 u36 36)⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R (R Z7296 u16 16) u80 80),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u37 Z2287 37),Z3274,(R Z5375 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5432,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1351,(R (R (R Z7418 u16 16) u80 80) u85 85),Z1351,Z1351⟩,Z2392,Z3312⟩,⟨⟨Z300,(R Z5715 u36 36),Z300,Z300⟩,⟨Z1517,Z7719,Z1517,Z1517⟩,Z2630,Z3641⟩,⟨⟨Z706,(R (R Z6110 u16 16) u80 80),Z706,Z706⟩,(R (R Z1734 u36 36) u38 38),Z2887,Z4906⟩,⟨⟨Z1029,Z6988,Z1029,Z1029⟩,(R u102 Z2051 102),(R u121 Z3144 121),(R Z5138 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5472 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1392 91),(R (R Z7450 u16 16) u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u44 Z2441 44),Z3378⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z5760 u36 36),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1539,Z7787,Z1539,Z1539⟩,Z2677,Z3743⟩,⟨⟨Z830,(R (R Z6327 u16 16) u80 80),Z830,Z830⟩,(R Z1815 u97 97),(R u121 Z2933 121),(R Z5012 u36 36)⟩,⟨⟨(R u24 Z1099 24),Z7022,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R (R Z2166 u74 74) u108 108),Z3198,Z5176⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5504 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1428 91),(R (R Z7475 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2529 121),Z3496⟩,⟨⟨(R u91 Z557 91),(R Z5787 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1558 27),(R u37 Z2710 37),Z3813⟩,⟨⟨Z922,(R (R Z6789 u16 16) u80 80),Z922,Z922⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2974 121),Z5055⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R (R Z7080 u16 16) u80 80),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u44 Z2229 44),Z3251,Z5221⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5598 u36 36),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1501,(R Z7579 u85 85),Z1501,Z1501⟩,Z2583,Z3572⟩,⟨⟨Z647,(R Z5849 u56 56),Z647,Z647⟩,(R u91 Z1598 91),(R u102 Z2799 102),Z3864⟩,⟨⟨(R u91 Z967 91),(R (R Z6941 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1969 37),Z3052,(R Z5098 u56 56)⟩,⟨⟨(R u24 Z1206 24),(R (R Z7301 u16 16) u80 80),(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2339,Z3283,(R Z5379 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1357 u74 74),(R (R Z7434 u16 16) u80 80),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2415,Z3317⟩,⟨⟨Z326,Z5735,Z326,Z326⟩,⟨Z1527,Z7740,Z1527,Z1527⟩,Z2642,Z3651⟩,⟨⟨(R Z722 u74 74),(R (R (R Z6298 u16 16) u80 80) u85 85),(R Z722 u74 74),(R Z722 u74 74)⟩,(R u102 Z1750 102),Z2893,Z4914⟩,⟨⟨(R Z1036 u88 88),Z6998,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u72 Z2056 72),Z3172,Z5146⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5478,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1398 27),(R (R Z7455 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2449,Z3385⟩,⟨⟨(R u65 Z447 65),(R Z5772 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1543,Z7804,Z1543,Z1543⟩,Z2684,Z3750⟩,⟨⟨(R u65 Z866 65),Z6570,(R u65 Z866 65),(R u65 Z866 65)⟩,Z1850,(R u121 Z2942 121),Z5021⟩,⟨⟨Z1104,Z7029,Z1104,Z1104⟩,Z2207,Z3204,Z5180⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5508,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1447,(R (R Z7479 u16 16) u80 80),Z1447,Z1447⟩,Z2552,Z3519⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5796,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,(R u27 Z1566 27),Z2758,Z3818⟩,⟨⟨Z929,Z6830,Z929,Z929⟩,(R u102 (R u101 Z1935 101) 102),(R u121 Z2978 121),Z5081⟩,⟨⟨(R u24 Z1152 24),Z7128,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u44 Z2236 44),Z3260,(R Z5309 u56 56)⟩⟩,⟨⟨⟨Z191,(R Z5615 u36 36),Z191,Z191⟩,⟨Z1505,(R Z7595 u85 85),Z1505,Z1505⟩,Z2589,Z3591⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5853 u56 56),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R Z1629 u16 16),(R Z2829 u56 56),Z3874⟩,⟨⟨(R u91 Z982 91),(R (R Z6945 u16 16) u80 80),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 Z1973 37),Z3093,Z5115⟩,⟨⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z7386,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,Z2348,Z3294,(R Z5399 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5460 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1378 91),(R (R Z7439 u16 16) u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2430 u103 103) u109 109),Z3341⟩,⟨⟨(R u72 Z380 72),(R Z5747 u56 56),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1531,Z7758,Z1531,Z1531⟩,Z2647,Z3668⟩,⟨⟨(R Z749 u16 16),(R (R Z6311 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1762 u97 97),(R Z2907 u88 88),Z4958⟩,⟨⟨(R Z1041 u88 88),Z7004,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R (R Z2112 u97 97) u109 109),Z3181,(R Z5154 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5487,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1403 27),(R (R Z7460 u16 16) u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2482 u108 108),Z3441⟩,⟨⟨(R u10 Z481 10),(R Z5776 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1547,Z7811,Z1547,Z1547⟩,Z2690,Z3784⟩,⟨⟨Z898,(R (R Z6764 u16 16) u80 80),Z898,Z898⟩,Z1863,(R u57 Z2948 57),Z5033⟩,⟨⟨(R u24 Z1109 24),(R (R (R Z7069 u16 16) u80 80) u85 85),(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R Z2217 u108 108),Z3210,(R Z5187 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5547 u36 36) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1470,(R (R Z7485 u16 16) u80 80),Z1470,Z1470⟩,Z2560,Z3546⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5812 u56 56),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u91 Z1584 91),(R (R Z2779 u38 38) u56 56),Z3824⟩,⟨⟨Z933,(R (R Z6917 u16 16) u80 80),Z933,Z933⟩,(R u102 (R u101 Z1939 101) 102),Z2998,Z5085⟩,⟨⟨Z1193,Z7146,Z1193,Z1193⟩,(R u44 (R Z2245 u36 36) 44),Z3267,(R Z5369 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z5670 u36 36),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1509,(R Z7607 u85 85),Z1509,Z1509⟩,Z2594,Z3616⟩,⟨⟨Z679,Z5872,Z679,Z679⟩,(R Z1655 u80 80),Z2841,Z3881⟩,⟨⟨(R u24 Z1001 24),(R Z6963 u85 85),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z3101 u108 108),(R Z5123 u56 56)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7405 u16 16) u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2354 u38 38),Z3301,(R Z5412 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18210 ok18210)
