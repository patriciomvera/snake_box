import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s41950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 6936669407425293664276) (lf 57349)) (node (lf 130854635823270) (lf 1116999922052169780) (lf 130854635823270) (lf 130854635823270)) (node (lf 184724396580942) (lf 1026906483659112476) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007699) (lf 98417296834572) (lf 1007699) (lf 1007699))) (node (node (lf 43432789794823) (lf 3277185) (lf 8191237158922709663770) (lf 43432789794823)) (node (lf 4362543145) (lf 1026937276360065108) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 8486285992607378423848) (lf 6241869851) (lf 6241869851)) (node (lf 16846250171) (lf 1112518861339328548) (lf 16846250171) (lf 16846250171))) (node (node (lf 120407060603027) (lf 131954482839580) (lf 990895278289190972) (lf 120407060603027)) (node (lf 9298023808194401697964) (lf 1135043458626453624) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 139649520484448) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841345) (lf 738671705165299724) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10773348927599102173188) (lf 102266125246522) (lf 8781713150650979549278) (lf 10773348927599102173188)) (node (lf 98531217785703672605851654) (lf 1080950782456741916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960547) (lf 9298276008120105762874) (lf 7449960547) (lf 7449960547)) (node (lf 3490077) (lf 1153052355081388044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138823) (lf 3293533) (lf 7231970434992514236436) (lf 1138823)) (node (lf 1532083) (lf 1035935129162006586) (lf 1532083) (lf 1532083)) (node (lf 51132995510293) (lf 9372062967922403770396) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 120954265763852) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 107214866432024) (lf 8707854079378573721626) (lf 7748434236364146507923)) (node (lf 67624059232283) (lf 1035945575126450262) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725718605853) (lf 9150620980841263448104) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 990899682174271556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 900827138461597726) (lf 8707755023276515573828) (lf 51131384569877)) (node (lf 12953575611) (lf 810734797835190296) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076771388835266596) (lf 1080973873409228846) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304224751857) (lf 999883785980035084) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8412526040113757855906) (lf 16107536523) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512069) (lf 963864888726962204) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091627) (lf 1144046259633373248) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211569) (lf 84667764260878) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 8707754996888236507156) (lf 4630683653)) (node (lf 134702859460773) (lf 1026927930309902400) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295802005) (lf 7896017198347805163550) (lf 14295802005) (lf 14295802005)) (node (lf 16980549813) (lf 16576544782) (lf 16980549813) (lf 16980549813))) (node (node (lf 954848892909928580) (lf 136348770959384) (lf 891802891542118436) (lf 954848892909928580)) (node (lf 68723839311931) (lf 136348770959456) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616360984732) (lf 1144013272942362676) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 139104127525053) (lf 1112518863621029958) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 17044242358287) (lf 94569275416616) (lf 9445804930211334963268) (lf 17044242358287)) (node (lf 11806492703664705601592) (lf 963869282075574296) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6913024071) (lf 8412553066105004310580) (lf 6913024071) (lf 6913024071)) (node (lf 3416479) (lf 990895278289027084) (lf 3416479) (lf 3416479))) (node (node (lf 15503581351) (lf 954858787842981934) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 7379508363183486566428) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167084) (lf 131955623198804) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391803) (lf 990895278289027086) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3424633) (lf 7231862351899992031258) (lf 1630343)) (node (lf 2023609) (lf 109964249792584) (lf 2023609) (lf 2023609)) (node (lf 14430036119) (lf 9371846796239801221150) (lf 14430036119) (lf 14430036119)) (node (lf 16712114361) (lf 1153057304226037780) (lf 16712114361) (lf 16712114361))) (node (node (lf 1261038683667218452) (lf 878300893853155356) (lf 8781650068370359042084) (lf 1261038683667218452)) (node (lf 103916399665309) (lf 131956831510630) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579599) (lf 954873083708735560) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304358985951) (lf 1062971569863491678) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1581215) (lf 1026913083346157608) (lf 999920069864292432) (lf 1581215)) (node (lf 11953940565910847266882) (lf 117654187327512) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121016393) (lf 1080990366486544436) (lf 8121016393) (lf 8121016393)) (node (lf 3195157) (lf 1071965570347876364) (lf 3195157) (lf 3195157))) (node (node (lf 130304812884133) (lf 1144021519413788718) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747535) (lf 7379562406379015110684) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 1144052852273938528) (lf 140203907735759) (lf 140203907735759)) (node (lf 3260741) (lf 1153030364848504846) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3342673) (lf 8117261028144852451348) (lf 155655)) (node (lf 130854635823270) (lf 1144021519816441908) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430150867) (lf 1134992876326617116) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 107760126033932) (lf 2007267) (lf 2007267))) (node (node (lf 1216014783430647814) (lf 85766403489816) (lf 891797393983979546) (lf 1216014783430647814)) (node (lf 8120639529) (lf 131955624009812) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 864783493874843688) (lf 14967087323) (lf 14967087323)) (node (lf 70926889607261) (lf 103359462211635) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 8043618172539944263818) (lf 1135014318951071772) (lf 1153024867290447932) (lf 8043618172539944263818)) (node (lf 9298023808193998979228) (lf 1144052856904466556) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007331) (lf 1135032461966671972) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590881) (lf 81369229328396) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 99517413499043) (lf 109962706640968) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093634) (lf 6862945485923151052828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 9371846814931498893376) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 882786895388639246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3375457) (lf 8191201126827155750932) (lf 1204363)) (node (lf 33538930286629) (lf 1135014320964337722) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262509879316) (lf 864785697058848798) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566565) (lf 130849266098188) (lf 8389566565) (lf 8389566565))) (node (node (lf 29138736029701) (lf 109964249595928) (lf 7231970443788607258660) (lf 29138736029701)) (node (lf 105016045559963) (lf 1117010368419266646) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718556701) (lf 900815594529030190) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 1112511166905303108) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361557) (lf 86870747512862) (lf 999906875724660804) (lf 10537361557)) (node (lf 12819325103) (lf 963857187447488536) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079493) (lf 9298113871936450363438) (lf 134706081079493) (lf 134706081079493)) (node (lf 1157564759124410608) (lf 846766893925957644) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 8412526040113757855876) (lf 136352529481848) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 131952939335708) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 1135017065582428232) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326257) (lf 846766893925957646) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1613957) (lf 3244399) (lf 999880487445594132) (lf 1613957)) (node (lf 9002857885867424759972) (lf 131954280783936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 9150395795362336374814) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040562678857908) (lf 130853897093134) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087519248516) (lf 139647305891864) (lf 8781541981979301953572) (lf 954862087519248516)) (node (lf 35738221977629) (lf 138551552344160) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001999) (lf 131953878990906) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445872513899808129212) (lf 122057803939920) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52231030431759) (lf 878300894658461736) (lf 1071965570347958342) (lf 52231030431759)) (node (lf 17248559293) (lf 900822184887795736) (lf 17248559293) (lf 17248559293)) (node (lf 131407143526599) (lf 9297996781644673400884) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178765) (lf 1153024867290284044) (lf 3178765) (lf 3178765))) (node (node (lf 2751782949) (lf 107214061436974) (lf 2751782949) (lf 2751782949)) (node (lf 1925315) (lf 1080962877084827676) (lf 1925315) (lf 1925315)) (node (lf 9298240007367613317292) (lf 1135039061720793172) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309885) (lf 891820483057057806) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1646727) (lf 3187075) (lf 8781388854094412939290) (lf 1646727)) (node (lf 1564839) (lf 131954817695811) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 1035914782559698974) (lf 16711868629) (lf 16711868629)) (node (lf 8523849851) (lf 84670381948954) (lf 8523849851) (lf 8523849851))) (node (node (lf 153935386189846) (lf 900827138327379996) (lf 7305793462074738245692) (lf 153935386189846)) (node (lf 139100906021021) (lf 1135033559263707238) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144036915530088606) (lf 1144024268058640456) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358756543) (lf 84664140283916) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2617548835) (lf 131952670761000) (lf 1062971565098647632) (lf 2617548835)) (node (lf 125908377247941) (lf 16106913816) (lf 125908377247941) (lf 125908377247941)) (node (lf 8120999977) (lf 864793389479493690) (lf 8120999977) (lf 8120999977)) (node (lf 3408153) (lf 129749620490252) (lf 3408153) (lf 3408153))) (node (node (lf 129754989961380) (lf 900818890849321012) (lf 129754989961380) (lf 129754989961380)) (node (lf 5302181903) (lf 900805693824106524) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762366017742) (lf 1135039062794535012) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3227975) (lf 130849266335758) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 7231862348601457147924) (lf 548883)) (node (lf 167130062766120) (lf 900827140340645946) (lf 167130062766120) (lf 167130062766120)) (node (lf 14430134419) (lf 9150611967044938924060) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 108859637678092) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 92368305192984) (lf 8781541976481743814682) (lf 1812111379)) (node (lf 16711622837) (lf 1135023667417153620) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 9371846801737359360040) (lf 14967070931) (lf 14967070931)) (node (lf 70926889361469) (lf 1062952878165819452) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15944730714125) (lf 94568604327966) (lf 9445723861019995635772) (lf 15944730714125)) (node (lf 4362592287) (lf 783712100156669976) (lf 4362592287) (lf 4362592287)) (node (lf 6778806341) (lf 139654084264062) (lf 6778806341) (lf 6778806341)) (node (lf 14167680482238421270592) (lf 1071938082556772364) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 95119098552453) (lf 117660831809622) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489704943750) (lf 1080956280014962716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846282987) (lf 1035933474257371200) (lf 16846282987) (lf 16846282987)) (node (lf 3309861) (lf 999880487445102606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3514795) (lf 882786896194338836) (lf 1597587)) (node (lf 93091568025198314593337380) (lf 900827140743299136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 1135001674701570078) (lf 14295916741) (lf 14295916741)) (node (lf 7852564533) (lf 98416625664014) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980732527781374738436) (lf 13087014936) (lf 9445579732637779984420) (lf 83418980732527781374738436)) (node (lf 855787295844221082) (lf 1144031966183538774) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492372788973043740) (lf 900818893063913524) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 1112519962998456388) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 1035914785042776094) (lf 8191345268403510935620) (lf 121506572230805)) (node (lf 17114325167) (lf 1134993975837704216) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260036) (lf 1144009971320225838) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1157564758855909568) (lf 990882084149297164) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 6912532515) (lf 139651064365182) (lf 6912532515) (lf 6912532515)) (node (lf 876635) (lf 6641611578635998052380) (lf 876635) (lf 876635)) (node (lf 139104396091597) (lf 1080990367828721736) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506485) (lf 990882084149297166) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8191345242015231868948) (lf 1105927)) (node (lf 516153) (lf 1135012668542779456) (lf 516153) (lf 516153)) (node (lf 52232641372183) (lf 837756398552432670) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 846758101792555028) (lf 974935) (lf 974935))) (node (node (lf 5838725143) (lf 756690508633669660) (lf 1062939679261327396) (lf 5838725143)) (node (lf 11658630518499585720348) (lf 131956697292900) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 69825364451359) (lf 954868685662224448) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023824991) (lf 130849266335795) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 10671579287) (lf 900812293779554344) (lf 8781641079862801956934) (lf 10671579287)) (node (lf 565315) (lf 1035930175722176536) (lf 565315) (lf 565315)) (node (lf 1108016365720846534) (lf 900818887963639860) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3293453) (lf 999906875724562444) (lf 3293453) (lf 3293453))) (node (node (lf 12416524453) (lf 1035935128356700206) (lf 12416524453) (lf 12416524453)) (node (lf 8634058124478226382986) (lf 7379535384781250838556) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503516619794991923246) (lf 131956696973408) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408193) (lf 1062957271447273486) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646761) (lf 3416479) (lf 8117414153830718210074) (lf 1646761)) (node (lf 2023591) (lf 1135017066589290568) (lf 2023591) (lf 2023591)) (node (lf 14363033800) (lf 1144001175227203614) (lf 14363033800) (lf 14363033800)) (node (lf 8255266875) (lf 891811143516471332) (lf 8255266875) (lf 8255266875))) (node (node (lf 32437673615379) (lf 85771235885084) (lf 8707746011679214305340) (lf 32437673615379)) (node (lf 106115557073053) (lf 136355549110392) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329693) (lf 117659287683158) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106334) (lf 108856348885004) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15235063971) (lf 1134999474403246120) (lf 1153051255569743952) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 139654083887128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621351947657871400) (lf 9371846811632964010042) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3522841) (lf 1062970465587003404) (lf 3522841) (lf 3522841))) (node (node (lf 516143) (lf 107214464090164) (lf 516143) (lf 516143)) (node (lf 14966972615) (lf 9298059818845317169180) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762097385646) (lf 1135043461646352504) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3490121) (lf 1071977664975962126) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8191093040436098662420) (lf 1138821)) (node (lf 483379) (lf 102263910301754) (lf 483379) (lf 483379)) (node (lf 51132995625029) (lf 1117024659453181980) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 7986610188) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 95666840125464) (lf 1062934181703188506) (lf 14161191059)) (node (lf 1116998273120764072) (lf 117660831187030) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16846119067) (lf 8486529186987256873000) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 1112497972765573188) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237069837) (lf 878300893987373086) (lf 9445804925813288452156) (lf 51129237069837)) (node (lf 8523341883) (lf 85768349646872) (lf 8523341883) (lf 8523341883)) (node (lf 7852564549) (lf 8412553062806469427246) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002305) (lf 882790193923571724) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517413499013) (lf 125355869429860) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416071) (lf 837764099160358940) (lf 5436416071) (lf 5436416071)) (node (lf 200119438647402) (lf 1144019866924875840) (lf 200119438647402) (lf 200119438647402)) (node (lf 3244331) (lf 738675003700232206) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 9445615752638705991700) (lf 1409392645)) (node (lf 103916265447573) (lf 963877535526600768) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832804037) (lf 1080959578684112926) (lf 14832804037) (lf 14832804037)) (node (lf 16712114389) (lf 108863664209934) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136283283) (lf 126456924258328) (lf 8191237164420267802660) (lf 117110136283283)) (node (lf 1126004372998078618) (lf 126456924258400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 995415378645057692) (lf 1035926881885274164) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 141304224522429) (lf 135802974240838) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832607389) (lf 1134993976845107230) (lf 8707863109667572662340) (lf 14832607389)) (node (lf 4362592317) (lf 16107536408) (lf 4362592317) (lf 4362592317)) (node (lf 9003074083391570215076) (lf 7379535397975390371892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227907) (lf 1153011673150554124) (lf 3227907) (lf 3227907))) (node (node (lf 11745435815) (lf 864786795295408174) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 1080959578549895196) (lf 1794253) (lf 1794253)) (node (lf 139104127590573) (lf 1144046260170244168) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424567) (lf 1153011673150554126) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3539315) (lf 8781650059574266019860) (lf 4764917767)) (node (lf 1515699) (lf 954873081494143048) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 864777996316704798) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 98416223453204) (lf 2023639) (lf 2023639))) (node (node (lf 10671546503) (lf 783712106397941788) (lf 8707854084876131860516) (lf 10671546503)) (node (lf 106115557187765) (lf 1135032459752079460) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664121374) (lf 131954281644096) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634616894) (lf 140754065293392) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966841503) (lf 963862688562855976) (lf 9445732873716808532038) (lf 14966841503)) (node (lf 1728707) (lf 131954280759320) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 1080980470881746996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244303) (lf 108857020432396) (lf 3244303) (lf 3244303))) (node (node (lf 163831125229602) (lf 1116988374428614702) (lf 163831125229602) (lf 163831125229602)) (node (lf 129757137707204) (lf 8486340029205837201436) (lf 129757137707204) (lf 129757137707204)) (node (lf 140203907735787) (lf 138554572243040) (lf 140203907735787) (lf 140203907735787)) (node (lf 3547567) (lf 990900775847247886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 17985282052) (lf 3383707) (lf 9445579727140221845530) (lf 17985282052)) (node (lf 4362543157) (lf 963886881576763476) (lf 4362543157) (lf 4362543157)) (node (lf 16644735176) (lf 1026915284315570216) (lf 16644735176) (lf 16644735176)) (node (lf 16980598971) (lf 135800692539428) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404369013426366930962) (lf 1035913685531148316) (lf 8191246184813662093372) (lf 10404369013426366930962)) (node (lf 139100905971885) (lf 138554572824700) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585337444088922204) (lf 126455380754528) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9408965512754617893054) (lf 129749619949580) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773132748219717271556) (lf 95669055479854) (lf 9445732885811436437596) (lf 10773132748219717271556)) (node (lf 56630687899719) (lf 6862900449926877265948) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 1135009369001033786) (lf 7449976939) (lf 7449976939)) (node (lf 3277083) (lf 1071978764487606284) (lf 3277083) (lf 3277083))) (node (node (lf 7449468943) (lf 1035935128759353396) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412361) (lf 963856088607408156) (lf 53331750412361) (lf 53331750412361)) (node (lf 17181843694) (lf 7986069516) (lf 17181843694) (lf 17181843694)) (node (lf 3260747) (lf 1153043558988234766) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 7231817312605183361044) (lf 155653)) (node (lf 15973343398) (lf 1135006071473012788) (lf 15973343398) (lf 15973343398)) (node (lf 184724396580936) (lf 1035913683048071196) (lf 184724396580936) (lf 184724396580936)) (node (lf 111830139851395718072385586) (lf 135800692178956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 43433863667727) (lf 3309953) (lf 8707745992987516633114) (lf 43433863667727)) (node (lf 4362543129) (lf 1035944471856726100) (lf 4362543129) (lf 4362543129)) (node (lf 8255168603) (lf 6862999535715749363752) (lf 8255168603) (lf 8255168603)) (node (lf 16846119099) (lf 882808893070671932) (lf 16846119099) (lf 16846119099))) (node (node (lf 120409073868947) (lf 1116978478823964700) (lf 999902477678149692) (lf 120409073868947)) (node (lf 9298023808194401697948) (lf 1144050654123114616) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772459235) (lf 1035953270164340836) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808609) (lf 846758097832804364) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 95119098552483) (lf 107214867365946) (lf 9445804944504986124382) (lf 95119098552483)) (node (lf 98531217821735768159698950) (lf 9371657643955939688476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255299691) (lf 900825485033406528) (lf 8255299691) (lf 8255299691)) (node (lf 3359007) (lf 693635708220506126) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204359) (lf 3342685) (lf 7305757411287486660628) (lf 1204359)) (node (lf 1466531) (lf 131953878720570) (lf 1466531) (lf 1466531)) (node (lf 64327672045589) (lf 9372080982320913285148) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131109) (lf 122057803939852) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 105562444922904) (lf 8781641055673546145818) (lf 1220629)) (node (lf 4228341787) (lf 131955757768790) (lf 4228341787) (lf 4228341787)) (node (lf 68725987057749) (lf 1117024660258488360) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 999906875724562483) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51131384569869) (lf 954870333990141982) (lf 8781541999571487998020) (lf 51131384569869)) (node (lf 12953575599) (lf 837756396002066456) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681093) (lf 9298059828740921819182) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224751809) (lf 1062934181702746124) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8412490009117514285188) (lf 16107536451) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646791) (lf 94568469757980) (lf 1646791) (lf 1646791)) (node (lf 132507057873069) (lf 9371900862525073948744) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244337) (lf 990876586591076366) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 8781541973183208931348) (lf 4630814725)) (node (lf 134702859460757) (lf 1035933476740448320) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443416725) (lf 810734800788160542) (lf 16443416725) (lf 16443416725)) (node (lf 16443547861) (lf 120958292295694) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087519248530) (lf 136352529055768) (lf 8117459195324550135844) (lf 954862087519248530)) (node (lf 33539064504349) (lf 136352529055840) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 864793394579767354) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 120958292295760) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636696870927) (lf 107213927809064) (lf 990900775847329862) (lf 34636696870927)) (node (lf 12953575613) (lf 98962489376792) (lf 12953575613) (lf 12953575613)) (node (lf 7449927751) (lf 8486340042399976734772) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 999902477677985804) (lf 3514795) (lf 3514795))) (node (node (lf 15503515783) (lf 954870335063883822) (lf 15503515783) (lf 15503515783)) (node (lf 1925327) (lf 810733701276532764) (lf 1925327) (lf 1925327)) (node (lf 8855504637150434525356) (lf 1117009263874277460) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3440955) (lf 999902477677985806) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 7305649328194964455450) (lf 13355901063)) (node (lf 1564851) (lf 1026930679290298440) (lf 1564851) (lf 1564851)) (node (lf 122609976631447) (lf 963857188119035934) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018041) (lf 882803943590625306) (lf 17249018041) (lf 17249018041))) (node (node (lf 153933305790484) (lf 878304192388087836) (lf 9445732855025110859812) (lf 153933305790484)) (node (lf 139100906021045) (lf 131956831969382) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 109962706288712) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985919) (lf 1071986461673111660) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1581213) (lf 1026927928699289640) (lf 1062970465587003472) (lf 1581213)) (node (lf 11953868501719538221060) (lf 131955757334552) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016361) (lf 1117024661063794740) (lf 8121016361) (lf 8121016361)) (node (lf 3227925) (lf 1153030364848504844) (lf 3227925) (lf 3227925))) (node (node (lf 12617883812) (lf 837768496066019380) (lf 12617883812) (lf 12617883812)) (node (lf 5436465167) (lf 864776896805077020) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735727) (lf 1080990369707769956) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293509) (lf 120952453726222) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286727) (lf 3342675) (lf 8707556838504631844884) (lf 286727)) (node (lf 4362461225) (lf 864793392365174842) (lf 4362461225) (lf 4362461225)) (node (lf 14698586323) (lf 1144000075715575836) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 135802839924748) (lf 2007251) (lf 2007251))) (node (node (lf 1216014783430770703) (lf 107212852920344) (lf 8117459189826991996954) (lf 1216014783430770703)) (node (lf 8120639513) (lf 1117009265149542484) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 1080969474959999016) (lf 14832853203) (lf 14832853203)) (node (lf 68727732019293) (lf 103366106153020) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618171440365453450) (lf 1144000076588236828) (lf 8191345264005464424508) (lf 8043618171440365453450)) (node (lf 1564735) (lf 711654505045000216) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 131956831780966) (lf 15772442787) (lf 15772442787)) (node (lf 70926889590849) (lf 990873288056143884) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125905692565667) (lf 109964250415176) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 7379454319987958022172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726115) (lf 954868680561950784) (lf 15906726115) (lf 15906726115)) (node (lf 3195173) (lf 891794094777597966) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3408225) (lf 8707709960891962720276) (lf 1335435)) (node (lf 33538930286613) (lf 1144016569262653498) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308434414017740820) (lf 963864888861179934) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566549) (lf 140749501890572) (lf 8389566549) (lf 8389566549))) (node (node (lf 46730922074117) (lf 116561319460888) (lf 7305757420083579682852) (lf 46730922074117)) (node (lf 138001528627387) (lf 1135024763170685014) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492374438441861204) (lf 131953073684526) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 1062957276212330564) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12684861595) (lf 107212987695134) (lf 1062957271447371844) (lf 12684861595)) (node (lf 12819325087) (lf 86867861291032) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 131953073061934) (lf 134706081079461) (lf 134706081079461)) (node (lf 9482770506747171700928) (lf 882795691481792524) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1368103) (lf 138550008963196) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 1116987276057837596) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 1144024264971386952) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375413) (lf 882795691481792526) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1062930883168305172) (lf 11074183301)) (node (lf 9002857885867424759956) (lf 131954483134528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 9297969747952281223198) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991351) (lf 140746079264782) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 139651063988248) (lf 9445624768634053771300) (lf 1237015)) (node (lf 68723839311925) (lf 139647305891936) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701911) (lf 1116994973712973882) (lf 69825498701911) (lf 69825498701911)) (node (lf 9335178535360133824700) (lf 135804584968272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551816850382935736334) (lf 837761898996252712) (lf 1153030364848586822) (lf 10551816850382935736334)) (node (lf 17248559289) (lf 954865381221548056) (lf 17248559289) (lf 17248559289)) (node (lf 131407143526567) (lf 864790090944610356) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195149) (lf 891820483057057804) (lf 3195149) (lf 3195149))) (node (node (lf 335909) (lf 1026916381881040942) (lf 335909) (lf 335909)) (node (lf 1925339) (lf 9150395794262824747036) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 1144046260975550548) (lf 1957999) (lf 1957999)) (node (lf 3326269) (lf 107757508788238) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13490266247) (lf 3219847) (lf 7231970438291049119770) (lf 13490266247)) (node (lf 1564823) (lf 131954818703432) (lf 1564823) (lf 1564823)) (node (lf 16711868617) (lf 131951999320094) (lf 16711868617) (lf 16711868617)) (node (lf 8389615675) (lf 135800021450778) (lf 8389615675) (lf 8389615675))) (node (node (lf 153935386189844) (lf 954848892238331932) (lf 882808886426894396) (lf 153935386189844)) (node (lf 106115557138605) (lf 1135033563021803622) (lf 106115557138605) (lf 106115557138605)) (node (lf 1144036915530023070) (lf 116559776055380) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 140204578824415) (lf 90162369511436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 303139) (lf 131954482937896) (lf 1071978764487606352) (lf 303139)) (node (lf 117111747289221) (lf 136347495694360) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778593321) (lf 1080969476167958586) (lf 6778593321) (lf 6778593321)) (node (lf 3424537) (lf 130849266335756) (lf 3424537) (lf 3424537))) (node (node (lf 129754989961380) (lf 900827139937992756) (lf 129754989961380) (lf 129754989961380)) (node (lf 7449862223) (lf 8486403079600620503068) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017710) (lf 1117024664419237990) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3293511) (lf 140746078945294) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 7305649324896429572116) (lf 548899)) (node (lf 20401618984) (lf 954865384912748602) (lf 20401618984) (lf 20401618984)) (node (lf 14698569875) (lf 9298185919634883772444) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 135802974158860) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 107213658325016) (lf 9445624763136495632410) (lf 5570207763)) (node (lf 12953526441) (lf 1144030862913814612) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 131952670408744) (lf 16846151899) (lf 16846151899)) (node (lf 68727329366109) (lf 1112518862949941308) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025429) (lf 107213927727134) (lf 8781650081564498575420) (lf 33537051025429)) (node (lf 8523358271) (lf 810733698323546136) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 1135043457082949752) (lf 7852630117) (lf 7852630117)) (node (lf 14167680481138641207360) (lf 1153002877057400844) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 125905692598437) (lf 11543863392) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 9150341751067296202780) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 131954281021504) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 1062930883167813646) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597603) (lf 3539297) (lf 8117450179329202356244) (lf 1597603)) (node (lf 93091568025198314593337364) (lf 954868683447631936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 1144008873956327454) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 98417296834574) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840616371454885892) (lf 125353654517784) (lf 7305793448880598712356) (lf 83418980840616371454885892)) (node (lf 1126004373065261234) (lf 125353654517856) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103053766869) (lf 954862088592457780) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719037) (lf 108857020432435) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 1035935127282958366) (lf 8707854102468317904964) (lf 121508719730843)) (node (lf 17114325151) (lf 837761893560287256) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260004) (lf 1080989266572247086) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1157563659344281792) (lf 999889283538255884) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 6912598055) (lf 810743599766863918) (lf 6912598055) (lf 6912598055)) (node (lf 1486246157188972610) (lf 7895990175650529263644) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104396091565) (lf 9371981927318366765128) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522869) (lf 999889283538255886) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1543626759) (lf 3359091) (lf 8707854076080038838292) (lf 1543626759)) (node (lf 466967) (lf 1135014321366990912) (lf 466967) (lf 466967)) (node (lf 12618104422856248672278) (lf 8486340030305348829214) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 882803943187972116) (lf 2040055) (lf 2040055))) (node (node (lf 5838659591) (lf 878294296783290396) (lf 1071946878650286116) (lf 5838659591)) (node (lf 11658900736126696767540) (lf 131956697751652) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 69825364418591) (lf 105564659777600) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 130853897093200) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12819095707) (lf 900827139132686376) (lf 9445723866517553774662) (lf 12819095707)) (node (lf 581699) (lf 1116994970222805016) (lf 581699) (lf 581699)) (node (lf 1108016365720846502) (lf 9298059832039456702516) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326221) (lf 1062957271447273484) (lf 3326221) (lf 3326221))) (node (node (lf 101166412513444) (lf 131953073414190) (lf 101166412513444) (lf 101166412513444)) (node (lf 14832738501) (lf 7822257242551085383708) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538449985582) (lf 1135032458745249888) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3440961) (lf 1071964470836232206) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109962438164612) (lf 3441021) (lf 8191201130125690634266) (lf 109962438164612)) (node (lf 2023575) (lf 1135017070347386952) (lf 2023575) (lf 2023575)) (node (lf 16644751572) (lf 864785697729937448) (lf 16644751572) (lf 16644751572)) (node (lf 17114833147) (lf 1112497970618089508) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404224882845128286226) (lf 107212853477404) (lf 9445615774628938547260) (lf 10404224882845128286226)) (node (lf 139101174472877) (lf 136355549569144) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329681) (lf 131955758039126) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099734106302) (lf 5368823820) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1017911383462019235) (lf 1135014319756378152) (lf 1153052355081388112) (lf 1017911383462019235)) (node (lf 8412670170696942895236) (lf 774706007795548188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621361843396739112) (lf 8412670162993851039802) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3162395) (lf 1071977664975962124) (lf 3162395) (lf 3162395))) (node (node (lf 385039) (lf 1026919680415924276) (lf 385039) (lf 385039)) (node (lf 16040714439) (lf 9371846795140289593372) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 1144050660901109880) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3539273) (lf 1153042459476590606) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 8707601874500905631764) (lf 1204357)) (node (lf 417827) (lf 107214866743354) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 1135039057962696732) (lf 51132995624981) (lf 51132995624981)) (node (lf 1728691) (lf 16576544780) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 107214061027352) (lf 1071941381092147226) (lf 10403111059)) (node (lf 1531963) (lf 1026938372113596502) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1080989266169593896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 107764152664132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569883) (lf 837756401438113822) (lf 891820483728162884) (lf 51131384569883)) (node (lf 4228243487) (lf 1035913683047514136) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 8486340039101441851438) (lf 6778560549) (lf 6778560549)) (node (lf 141304358969585) (lf 891797393312530444) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 125906229502117) (lf 125357413204068) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 864785696924631068) (lf 5436416069) (lf 5436416069)) (node (lf 1639378441399517284) (lf 1080989267780206656) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309867) (lf 846761396367736846) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 891794095449096212) (lf 2483134469)) (node (lf 101716973625493) (lf 105562445185088) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482325) (lf 6862999530218191224862) (lf 16443482325) (lf 16443482325)) (node (lf 16712114357) (lf 135802974158862) (lf 16712114357) (lf 16712114357))) (node (node (lf 117110136348821) (lf 16107266072) (lf 8707745998485074772004) (lf 117110136348821)) (node (lf 1548349) (lf 16107266144) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 131953476337716) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 1112510067527876678) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730837) (lf 1135014319085289502) (lf 8781650085962545086532) (lf 121508719730837)) (node (lf 4362575929) (lf 138550008840216) (lf 4362575929) (lf 4362575929)) (node (lf 1099008066820014244) (lf 7822257255745224917044) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3252619) (lf 882808885621522444) (lf 3252619) (lf 3252619))) (node (node (lf 11342766215) (lf 878307492130979886) (lf 11342766215) (lf 11342766215)) (node (lf 1925325) (lf 9297942725255005323292) (lf 1925325) (lf 1925325)) (node (lf 130307497500845) (lf 9372062992111659581512) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506487) (lf 882808885621522446) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 9445732846229017837588) (lf 4765048839)) (node (lf 1564857) (lf 954873085252239432) (lf 1564857) (lf 1564857)) (node (lf 14430134423) (lf 1080969474288910366) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 999897533499818004) (lf 2039929) (lf 2039929))) (node (node (lf 14429708439) (lf 783712101566103580) (lf 8781641061171104284708) (lf 14429708439)) (node (lf 106115557187757) (lf 1135032463510175844) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699612375) (lf 1116998272247857216) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711701987074490430) (lf 999920075568562268) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 999903581552459926) (lf 963877533915988008) (lf 8781713137456840015942) (lf 999903581552459926)) (node (lf 1859779) (lf 109957605818392) (lf 1859779) (lf 1859779)) (node (lf 8121016421) (lf 131953475715124) (lf 8121016421) (lf 8121016421)) (node (lf 3260687) (lf 990900775847247884) (lf 3260687) (lf 3260687))) (node (node (lf 163834346455074) (lf 1116999921649516590) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695823) (lf 1080966175619760156) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 139654083887200) (lf 140203907735783) (lf 140203907735783)) (node (lf 3178821) (lf 999907975236206606) (lf 3178821) (lf 3178821)))) (node (node (node (lf 17985404941) (lf 3441023) (lf 7305793443383040573466) (lf 17985404941)) (node (lf 3825639465) (lf 116557561462868) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 131952939434024) (lf 1794139) (lf 1794139)) (node (lf 17114816747) (lf 1112510065246175268) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404369013426501148690) (lf 1035935127148740636) (lf 8707755018878469062716) (lf 10404369013426501148690)) (node (lf 139100905971869) (lf 139654083993726) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585337444088922192) (lf 16107536480) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 2105473) (lf 130849265795084) (lf 2105473) (lf 2105473))) (node (node (lf 10773348927599102173218) (lf 107214062059566) (lf 8781713149551467921500) (lf 10773348927599102173218)) (node (lf 56630687883271) (lf 7895918118056491204636) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742819) (lf 1080989267377553466) (lf 7315742819) (lf 7315742819)) (node (lf 3293467) (lf 1153043558988234764) (lf 3293467) (lf 3293467))) (node (node (lf 3154436111) (lf 131953476067380) (lf 3154436111) (lf 3154436111)) (node (lf 1513262256791076936) (lf 8486466129995403804700) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17181843692) (lf 16576004108) (lf 17181843692) (lf 17181843692)) (node (lf 3293515) (lf 1153051255569743886) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 7305604288900155785236) (lf 286725)) (node (lf 15973466287) (lf 1135014320561684532) (lf 15973466287) (lf 15973466287)) (node (lf 5839167571) (lf 131951865102364) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 107756703342604) (lf 2023669) (lf 2023669))) (node (node (lf 1215997190170861574) (lf 3342721) (lf 8781532969282489057306) (lf 1215997190170861574)) (node (lf 8120705081) (lf 1035944475614822484) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 8412553059507934543912) (lf 6376087579) (lf 6376087579)) (node (lf 9372081034554964132026) (lf 1112496872717058108) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6862900449933387776138) (lf 1116999920441557020) (lf 1062952873400860732) (lf 6862900449933387776138)) (node (lf 9298023808194401632412) (lf 1144050657881211000) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369789603) (lf 131956697563236) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808577) (lf 882786895388639244) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517145063587) (lf 105564660129856) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 774711505353768988) (lf 127008023060679) (lf 127008023060679)) (node (lf 909419) (lf 1080973874617188416) (lf 909419) (lf 909419)) (node (lf 3408159) (lf 738671705165299726) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335431) (lf 3162463) (lf 846758099175309332) (lf 1335431)) (node (lf 1466515) (lf 1116994971498381370) (lf 1466515) (lf 1466515)) (node (lf 64327135043605) (lf 6862945487022662680606) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 129754385448972) (lf 8121131093) (lf 8121131093))) (node (node (lf 29139004497941) (lf 107215269134360) (lf 9445723842328297963546) (lf 29139004497941)) (node (lf 8254873627) (lf 131955758227542) (lf 8254873627) (lf 8254873627)) (node (lf 53332555767837) (lf 1135039058768003112) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 999906881429028932) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10478164998020038606868) (lf 963857191004717086) (lf 9445624786226239815748) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 900806791724777496) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681061) (lf 9371846805035894243374) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224686273) (lf 1071941381091704844) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8412526037914533249156) (lf 16107724972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646789) (lf 1026915283510263836) (lf 1646789) (lf 1646789)) (node (lf 139104127639781) (lf 131954817892424) (lf 139104127639781) (lf 139104127639781)) (node (lf 3260721) (lf 1062934181702746126) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1220741) (lf 3162479) (lf 9445624759837960749076) (lf 1220741)) (node (lf 134702322458773) (lf 1035935129564659776) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 8486313008707584557086) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 122057803939854) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087049461892) (lf 138547794247704) (lf 8191246171619522560036) (lf 954862087049461892)) (node (lf 68723570860085) (lf 138547794247776) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 900822191598796858) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131196) (lf 135804450734160) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882915343) (lf 783718703467708456) (lf 999907975236288582) (lf 52228882915343)) (node (lf 17248559295) (lf 1116991671687872536) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 1080966177230372916) (lf 7449927719) (lf 7449927719)) (node (lf 3547567) (lf 1062952873400696844) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 963865987097739310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695883) (lf 8412526031313100505116) (lf 1695883) (lf 1695883)) (node (lf 9298240007368015970476) (lf 1135023662652194900) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3506491) (lf 1062952873400696846) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 738675006653104154) (lf 13356032135)) (node (lf 1466535) (lf 1035937878545055816) (lf 1466535) (lf 1466535)) (node (lf 9076798001593970114710) (lf 9298122870339612098590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 1112496870435356698) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1261038683667218452) (lf 878307490923020316) (lf 9445795905419894161444) (lf 1261038683667218452)) (node (lf 103916399599773) (lf 1117019160754192486) (lf 103916399599773) (lf 103916399599773)) (node (lf 1144036915530088654) (lf 131954818515016) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304358887647) (lf 1153057310265835630) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12886196380) (lf 1035920282600914984) (lf 1071977664975962192) (lf 12886196380)) (node (lf 11953940559313576148996) (lf 1135024762163740696) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912811049) (lf 1135039059573309492) (lf 6912811049) (lf 6912811049)) (node (lf 3277077) (lf 120952453726220) (lf 3277077) (lf 3277077))) (node (node (lf 15839109284) (lf 864790093830291508) (lf 15839109284) (lf 15839109284)) (node (lf 6375989319) (lf 1080969474154692636) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 9150621013826612281444) (lf 140203773452495) (lf 140203773452495)) (node (lf 3342661) (lf 122052099571726) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548871) (lf 3375445) (lf 9445426601454356086804) (lf 548871)) (node (lf 20401471528) (lf 878307492936286266) (lf 20401471528) (lf 20401471528)) (node (lf 14295916691) (lf 8486529180390187106332) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 108856349188108) (lf 2007219) (lf 2007219))) (node (node (lf 9961593105864873598982) (lf 86870746972184) (lf 8191246166121964421146) (lf 9961593105864873598982)) (node (lf 12953526453) (lf 1117009268907638868) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 8412616109902717845544) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 103362079621180) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043618172539877081226) (lf 1144021518205829148) (lf 8707854098070271393852) (lf 8043618172539877081226)) (node (lf 4362592315) (lf 756690501989793816) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 136355549380728) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889394241) (lf 999880487445102604) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125906229436579) (lf 116559776407636) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 8412471988117571960860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 1080980471687053376) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 81369229328398) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3440993) (lf 9445579723841686962196) (lf 1597579)) (node (lf 33538661720085) (lf 1144021520219095098) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509764628) (lf 94568603975710) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566517) (lf 140754065293324) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 117660831105048) (lf 846766895268331556) (lf 46732801155093)) (node (lf 138001394393243) (lf 1135024766928781398) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839366271999406669852) (lf 837768498280611892) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 1112518863486812228) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832345243) (lf 1026907585788018718) (lf 1071964470836330564) (lf 14832345243)) (node (lf 17114325179) (lf 1035914782559158296) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 1116988373153349678) (lf 130307497435301) (lf 130307497435301)) (node (lf 1157564759124410560) (lf 891802890870751244) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 3154452519) (lf 138551552737404) (lf 3154452519) (lf 3154452519)) (node (lf 745539) (lf 1135001674567352348) (lf 745539) (lf 745539)) (node (lf 132507057823949) (lf 1080989268317077576) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391797) (lf 891802890870751246) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 1071938082557263892) (lf 13221666949)) (node (lf 9002839869819446395028) (lf 1116998270033264704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 7379535385880762466334) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 140754065293326) (lf 1040503) (lf 1040503))) (node (node (lf 2080579607) (lf 711654512359882780) (lf 990882084149657636) (lf 2080579607)) (node (lf 68723839311901) (lf 139651063988320) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690001951) (lf 1135009372222488634) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872510601273245884) (lf 129754385449040) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10551960982613777399830) (lf 864783496760524840) (lf 8191345269503022563398) (lf 10551960982613777399830)) (node (lf 1153027620231151800) (lf 963872580610506776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 127008828350631) (lf 1080969475765305396) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244301) (lf 107757508788236) (lf 3244301) (lf 3244301))) (node (node (lf 466985) (lf 1026927929101942830) (lf 466985) (lf 466985)) (node (lf 1794187) (lf 9297969746852769595420) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 9298276022413756923988) (lf 69826438291503) (lf 69826438291503)) (node (lf 3350935) (lf 990899676335603726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 3375485) (lf 7305757414586021543962) (lf 1384581)) (node (lf 2023615) (lf 1117002668079775816) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 1116979577060327454) (lf 16711852233) (lf 16711852233)) (node (lf 8523833435) (lf 1062947928685772826) (lf 8523833435) (lf 8523833435))) (node (node (lf 32437673631771) (lf 954870333855924252) (lf 8117450201319434911804) (lf 32437673631771)) (node (lf 106115557138589) (lf 1144040758518464614) (lf 106115557138589) (lf 106115557138589)) (node (lf 1144036915261587614) (lf 131955623821396) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 140204578824383) (lf 103358119657484) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6644080675) (lf 1116985075893731368) (lf 1153043558988234832) (lf 6644080675)) (node (lf 8412670172896167502018) (lf 138546787385368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8120770601) (lf 8412616119798322495546) (lf 8120770601) (lf 8120770601)) (node (lf 3473689) (lf 140746078945292) (lf 3473689) (lf 3473689))) (node (node (lf 1433647) (lf 954870335466537012) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 1080973872201269276) (lf 6375989263) (lf 6375989263)) (node (lf 8855513644349823500462) (lf 1135039062928752742) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424585) (lf 999920069864292366) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 9518817198302440767492) (lf 3408215) (lf 738671708118220820) (lf 9518817198302440767492)) (node (lf 1466419) (lf 963872584167505978) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 1080990364875931676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 5369126924) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 11543863320) (lf 990876586591518746) (lf 10134659219)) (node (lf 16711688377) (lf 1144030866671910996) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 1134999473396383784) (lf 14967070875) (lf 14967070875)) (node (lf 68726792364093) (lf 891820483057057843) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069845) (lf 783713205909569566) (lf 9445732868219250393148) (lf 51129237069845)) (node (lf 4228341807) (lf 837755296490422296) (lf 4228341807) (lf 4228341807)) (node (lf 7315693637) (lf 1144050656337707128) (lf 7315693637) (lf 7315693637)) (node (lf 141304359002361) (lf 738675003700232204) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229469349) (lf 11543511107) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 783720903631814684) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478821) (lf 1116998268757999680) (lf 68726792478821) (lf 68726792478821)) (node (lf 3162411) (lf 1071938082556772366) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 8707745989688981749780) (lf 7158066364012550996100)) (node (lf 93091568007182266614972436) (lf 954870336271843392) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330785989) (lf 6641611579735509680158) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582645) (lf 103366105989134) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516339626131) (lf 125357412614168) (lf 882795692287361060) (lf 99516339626131)) (node (lf 9224227824150620029082) (lf 125357412614240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 98967590010932) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653533) (lf 108863664291910) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684861589) (lf 1116979578335592478) (lf 8781641078763290329156) (lf 12684861589)) (node (lf 9371810785588751483038) (lf 109962706092056) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1062975421309026468) (lf 1135039059170656302) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162371) (lf 1062939679260966924) (lf 3162371) (lf 3162371))) (node (node (lf 6912532487) (lf 878300895061114926) (lf 6912532487) (lf 6912532487)) (node (lf 1695949) (lf 783712103512260636) (lf 1695949) (lf 1695949)) (node (lf 132507057627309) (lf 1117024662405972040) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359031) (lf 1062939679260966926) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3391859) (lf 8781641052375011262484) (lf 2617368583)) (node (lf 516119) (lf 1144019867797536832) (lf 516119) (lf 516119)) (node (lf 12618104422856248573974) (lf 9150422816960100646942) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089207) (lf 891811142442729492) (lf 2089207) (lf 2089207))) (node (node (lf 10671546515) (lf 94568470110236) (lf 1153011673150914596) (lf 10671546515)) (node (lf 11658900736126696767516) (lf 1117018061242564708) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 105785658228184424664186958) (lf 1026926279700283456) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634747998) (lf 130849870561360) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14966579355) (lf 954855489308098600) (lf 8707863110767084290118) (lf 14966579355)) (node (lf 1614019) (lf 1135009369000722456) (lf 1614019) (lf 1614019)) (node (lf 1108012517094375590) (lf 9371846808334429126708) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162383) (lf 1071964470836232204) (lf 3162383) (lf 3162383))) (node (node (lf 7181131823) (lf 131953072824366) (lf 7181131823) (lf 7181131823)) (node (lf 15906480325) (lf 837755299040804892) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538181550126) (lf 131956831207520) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506497) (lf 1153029265336860686) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1269899) (lf 3539325) (lf 8707709964190497603610) (lf 1269899)) (node (lf 9076653869361316282518) (lf 1144024265844047944) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136353804878024) (lf 900814494748966952) (lf 136353804878024) (lf 136353804878024)) (node (lf 16980599019) (lf 98417297195044) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404368998033204142098) (lf 1026906486276390940) (lf 891816085681651772) (lf 10404368998033204142098)) (node (lf 139101174472861) (lf 138554572365948) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 1144031964640034902) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099733975230) (lf 120952453185548) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 1144006673658003496) (lf 8707863122861712195676) (lf 1351717)) (node (lf 8412670172895966150788) (lf 6420178592157042720796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361843262521384) (lf 8486457139288823463994) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3195163) (lf 1153042459476590604) (lf 3195163) (lf 3195163))) (node (node (lf 909359) (lf 1026927929504596020) (lf 909359) (lf 909359)) (node (lf 16040845519) (lf 8412670146501176623132) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363565) (lf 1144052859924365436) (lf 141303419363565) (lf 141303419363565)) (node (lf 3162443) (lf 1062971565098647566) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 8781388850795878055956) (lf 1335429)) (node (lf 417811) (lf 1026922978950807610) (lf 417811) (lf 417811)) (node (lf 46734814781461) (lf 1144046257217454108) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 120952453488652) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 107214463729688) (lf 1153006175592775706) (lf 14161207443)) (node (lf 34638710399003) (lf 1026938375871692886) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 9150611973642008690728) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 135802840023108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 878307491057238046) (lf 8117459212916736180292) (lf 33537050976269)) (node (lf 8523341871) (lf 131951864545304) (lf 8523341871) (lf 8523341871)) (node (lf 59930162274341) (lf 1080969475362652206) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358969537) (lf 84667764260876) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125906229436549) (lf 126455381057638) (lf 125906229436549) (lf 125906229436549)) (node (lf 1477224663142154308) (lf 900814493943660572) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 200119438647396) (lf 1117024661869101120) (lf 200119438647396) (lf 200119438647396)) (node (lf 3326251) (lf 882790193923571726) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 8117459186528457113620) (lf 4630618117)) (node (lf 134702591025317) (lf 107215269396544) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 7379508364282998194206) (lf 14832803989) (lf 14832803989)) (node (lf 16980549861) (lf 5369126926) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136283269) (lf 16106676248) (lf 8781532974780047196196) (lf 117110136283269)) (node (lf 35738222026805) (lf 16106913859) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135028616763637916) (lf 1116991675178090548) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139104664527037) (lf 1112511167039520838) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873428) (lf 1144001176099864606) (lf 9445732872617296904260) (lf 990895282651873428)) (node (lf 8657575997) (lf 131953072652312) (lf 8657575997) (lf 8657575997)) (node (lf 1892455) (lf 7896044232040197341236) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 891816085010481164) (lf 3260675) (lf 3260675))) (node (node (lf 15503532199) (lf 900815592314437678) (lf 15503532199) (lf 15503532199)) (node (lf 1679499) (lf 6862999529118679597084) (lf 1679499) (lf 1679499)) (node (lf 139104127393965) (lf 9372081006510169096264) (lf 139104127393965) (lf 139104127393965)) (node (lf 3522871) (lf 891816085010481166) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3375481) (lf 9445795896623801139220) (lf 1237127)) (node (lf 1515687) (lf 963880284506996808) (lf 1515687) (lf 1515687)) (node (lf 14967038151) (lf 900806793335734302) (lf 14967038151) (lf 14967038151)) (node (lf 13872528070710259515448) (lf 1062947928283119636) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 878297595318222876) (lf 9445723847825856102436) (lf 14429642887)) (node (lf 139101174472891) (lf 1144039659006836836) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610245099679) (lf 1135012670757371968) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457101795695841518534718) (lf 1062970470351863900) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302685) (lf 92368305651752) (lf 9445795924111591833670) (lf 1302685)) (node (lf 1613893) (lf 131954817695768) (lf 1613893) (lf 1613893)) (node (lf 6913040457) (lf 1135006070466150452) (lf 6913040457) (lf 6913040457)) (node (lf 3293455) (lf 999907975236206604) (lf 3293455) (lf 3293455))) (node (node (lf 163834346553390) (lf 1135002772938129454) (lf 163834346553390) (lf 163834346553390)) (node (lf 5436465223) (lf 9150422815860589019164) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 1135043453861691488) (lf 132507192058063) (lf 132507192058063)) (node (lf 3195205) (lf 1062958370958917646) (lf 3195205) (lf 3195205)))) (node (node (node (lf 147336437276676) (lf 3506559) (lf 882790194729222170) (lf 147336437276676)) (node (lf 3825639449) (lf 116561319559252) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 6862972514117985091624) (lf 6376104027) (lf 6376104027)) (node (lf 17114816731) (lf 999897534573559844) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 131951865454620) (lf 8781541995173441486908) (lf 102815008792731)) (node (lf 139100905906333) (lf 139654084452478) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088905808) (lf 136350985551968) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 70927023841401) (lf 140746078404620) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10773348921001831055364) (lf 98967590363188) (lf 9445795936206219739228) (lf 10773348921001831055364)) (node (lf 98531217821735768226848834) (lf 711654509474201628) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255283307) (lf 1117024661466447930) (lf 8255283307) (lf 8255283307)) (node (lf 3326235) (lf 1071986461069115404) (lf 3326235) (lf 3326235))) (node (node (lf 7449468943) (lf 131954483036212) (lf 7449468943) (lf 7449468943)) (node (lf 1513262256791076936) (lf 1080981568782778396) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007733) (lf 98416222961676) (lf 1007733) (lf 1007733)) (node (lf 3342667) (lf 1153052355081388046) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 693635711844433940) (lf 548869)) (node (lf 130854635823270) (lf 1144013270727770164) (lf 130854635823270) (lf 130854635823270)) (node (lf 102157552558725185994768402) (lf 1116978477548699676) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056437) (lf 107764152565772) (lf 2056437) (lf 2056437))) (node (node (lf 1216014782356905990) (lf 85771235328024) (lf 9445615755937240875034) (lf 1216014782356905990)) (node (lf 3825541145) (lf 131955623551060) (lf 3825541145) (lf 3825541145)) (node (lf 8255135771) (lf 8486340035802906968104) (lf 8255135771) (lf 8255135771)) (node (lf 2072701) (lf 891816092325429308) (lf 2072701) (lf 2072701))) (node (node (lf 8043492070650799079562) (lf 1134992877333479452) (lf 1071960072789819452) (lf 8043492070650799079562)) (node (lf 9298010295745849426076) (lf 1144052853146370172) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772475619) (lf 1117018063457157220) (lf 15772475619) (lf 15772475619)) (node (lf 70927023611969) (lf 891794094777597964) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125905424130211) (lf 107215270019136) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023109831) (lf 6641584557038233780252) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007723) (lf 9150485886046581620800) (lf 1007723) (lf 1007723)) (node (lf 3440927) (lf 846758097832804366) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597575) (lf 3318163) (lf 8117414150532183326740) (lf 1597575)) (node (lf 1482805) (lf 1135009370007896122) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 810742501530304542) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131061) (lf 135805524606988) (lf 8121131061) (lf 8121131061))) (node (node (lf 46731190542357) (lf 109960491499544) (lf 9445795899922336022554) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 1117010364661170262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 837765199745728558) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768189) (lf 999906877402497092) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10478164998020038606860) (lf 963877533244899358) (lf 990899676335702084) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 954849988058529816) (lf 17114341567) (lf 17114341567)) (node (lf 125909316706469) (lf 954858784957300782) (lf 125909316706469) (lf 125909316706469)) (node (lf 141303956250817) (lf 1153006175592333324) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 8412526040113556504708) (lf 136350985707640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647235) (lf 1035922482765021212) (lf 647235) (lf 647235)) (node (lf 130307900350637) (lf 1117002666804510792) (lf 130307900350637) (lf 130307900350637)) (node (lf 3309873) (lf 1153006175592333326) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3211631) (lf 990873288056635412) (lf 1351813)) (node (lf 6936804533563976614036) (lf 131954281373760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 1080962877219045406) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 129754385448974) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957683957892) (lf 138551552344088) (lf 8707755005684329529380) (lf 7822230220957683957892)) (node (lf 68723570860061) (lf 138546787385411) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034719) (lf 102266124894266) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445872513900345000124) (lf 122052099571763) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882882575) (lf 810740301231980584) (lf 1062958370958999622) (lf 52228882882575)) (node (lf 12953559225) (lf 1135006070465789976) (lf 12953559225) (lf 12953559225)) (node (lf 6912794663) (lf 9150422829054728552500) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 1071960072789655564) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 95666840535086) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 8486313007608072929308) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 9298185950421209350228) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3277117) (lf 1153024867290284046) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1384583) (lf 3539321) (lf 8117306067439661121562) (lf 1384583)) (node (lf 1466519) (lf 131954818244680) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 1026907583170740254) (lf 14430150857) (lf 14430150857)) (node (lf 2056315) (lf 98416626106394) (lf 2056315) (lf 2056315))) (node (node (lf 1261038683667218452) (lf 900805696709787676) (lf 9445804912619148918820) (lf 1261038683667218452)) (node (lf 139100906021037) (lf 1117019164512288870) (lf 139100906021037) (lf 139100906021037)) (node (lf 1004422578034032798) (lf 1135017068803883080) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304358887615) (lf 81365202747404) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1335331) (lf 1035935127954047016) (lf 1153042459476590672) (lf 1335331)) (node (lf 11953940565910645915652) (lf 125351037239320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121000009) (lf 1144046258828066868) (lf 8121000009) (lf 8121000009)) (node (lf 3375385) (lf 122052099571724) (lf 3375385) (lf 3375385))) (node (node (lf 15839232173) (lf 878307492533633076) (lf 15839232173) (lf 15839232173)) (node (lf 7449731143) (lf 9298023790048298139676) (lf 7449731143) (lf 7449731143)) (node (lf 140203773255855) (lf 1117024664285020260) (lf 140203773255855) (lf 140203773255855)) (node (lf 3162439) (lf 129749620490254) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 6936714443421567451156) (lf 286739)) (node (lf 20401618990) (lf 900822189384204346) (lf 20401618990) (lf 20401618990)) (node (lf 14698602707) (lf 1080989265364287516) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 108863664209932) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 107212987154456) (lf 8707755000186771390490) (lf 1204243)) (node (lf 12416622761) (lf 1135023663659057236) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 1080973873006575656) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492541) (lf 135802303152188) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1286173) (lf 756691608145297438) (lf 8781641074365243818044) (lf 1286173)) (node (lf 4362592303) (lf 94568469200920) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 138554572636284) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 1062930883167813644) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 99517413531813) (lf 116561320181844) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 8486258964412544385052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943843) (lf 1026926274868412480) (lf 16040943843) (lf 16040943843)) (node (lf 3260709) (lf 990873288056143886) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3490145) (lf 7305793440084505690132) (lf 1335443)) (node (lf 93089501971846011145191444) (lf 900825487919087680) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832804051) (lf 131952939352094) (lf 14832804051) (lf 14832804051)) (node (lf 7852564565) (lf 98416222961678) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801187861) (lf 9328918552) (lf 8117414159328276348964) (lf 46732801187861)) (node (lf 138001528610971) (lf 1144031962425442390) (lf 138001528610971) (lf 138001528610971)) (node (lf 12839492374438441861148) (lf 864790096044884020) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 1071964470836232243) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186389) (lf 1026927928028200990) (lf 1153029265336959044) (lf 103914386186389)) (node (lf 12819226783) (lf 1116979577059786776) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 1135002771931267118) (lf 134705543946405) (lf 134705543946405)) (node (lf 1157564759124345024) (lf 90165322481676) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 6912548903) (lf 139649520590974) (lf 6912548903) (lf 6912548903)) (node (lf 876611) (lf 1144008873822109724) (lf 876611) (lf 876611)) (node (lf 132507057823917) (lf 9371972920119112007752) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424565) (lf 90165322481678) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 1153002877057892372) (lf 13221798021)) (node (lf 9002857884217955877012) (lf 1116999922857476160) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470535) (lf 7822257243650597011486) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 693635714461679636) (lf 974951) (lf 974951))) (node (node (lf 5838675991) (lf 878288799225069596) (lf 999889283538616356) (lf 5838675991)) (node (lf 68723570810909) (lf 1035953271707844708) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 900825490133680192) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 135805524607056) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 878307491728326696) (lf 8707854103567829532742) (lf 10551960982613777367054)) (node (lf 1597507) (lf 102261024309272) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7822320306140008218676) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 990899676335603724) (lf 3260685) (lf 3260685))) (node (node (lf 11342766245) (lf 1035923581135798318) (lf 11342766245) (lf 11342766245)) (node (lf 1925259) (lf 7084387479601361141788) (lf 1925259) (lf 1925259)) (node (lf 13503584176538450182222) (lf 131955757416534) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3375425) (lf 999906875724562446) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1646725) (lf 3391869) (lf 846761397710192666) (lf 1646725)) (node (lf 1368215) (lf 1117002671837872200) (lf 1368215) (lf 1368215)) (node (lf 136353804878024) (lf 1134993975838244894) (lf 136353804878024) (lf 136353804878024)) (node (lf 8523833403) (lf 882803944261713956) (lf 8523833403) (lf 8523833403))) (node (node (lf 50031738724379) (lf 963877533110681628) (lf 8191237177614407335996) (lf 50031738724379)) (node (lf 139101174472885) (lf 1144040762276560998) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690051153) (lf 1135023665873649748) (lf 53332690051153) (lf 53332690051153)) (node (lf 140203773386943) (lf 107756703039500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11208532131) (lf 1116999921246863400) (lf 1071986461069115472) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 138554572242968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361843396968488) (lf 1080973874214535226) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3490073) (lf 999920069864292364) (lf 3490073) (lf 3490073))) (node (node (lf 385063) (lf 98965375418420) (lf 385063) (lf 385063)) (node (lf 7449731087) (lf 9150485866255372320796) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762365821102) (lf 1144046262183510118) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3457353) (lf 1062970465587003406) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 8117306064141126238228) (lf 1106053)) (node (lf 434227) (lf 963877535123947578) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 9150620974244193681436) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 12013142028) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 13087637528) (lf 999883785980477466) (lf 10403094675)) (node (lf 16711622825) (lf 117657073090646) (lf 16711622825) (lf 16711622825)) (node (lf 14698569883) (lf 1144006672785342504) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658419804) (lf 891820490371940420) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537051025421) (lf 878297595452440606) (lf 9445795918614033694780) (lf 33537051025421)) (node (lf 4228341791) (lf 963856087935844376) (lf 4228341791) (lf 4228341791)) (node (lf 7315693605) (lf 1144052855360962684) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002353) (lf 846761396367736844) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125905424130181) (lf 13087637600) (lf 125905424130181) (lf 125905424130181)) (node (lf 4899528773) (lf 810742501396086812) (lf 4899528773) (lf 4899528773)) (node (lf 200118431989860) (lf 1135012667535917120) (lf 200118431989860) (lf 200118431989860)) (node (lf 3195179) (lf 1153002877057400846) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3309929) (lf 8781532965983954173972) (lf 1089541)) (node (lf 103916265447589) (lf 963875882702389312) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330785941) (lf 7895990176750040891422) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114405) (lf 107764152565774) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525670547) (lf 126453166161944) (lf 8117450188125295378468) (lf 117108525670547)) (node (lf 1126003273486450842) (lf 126453166162016) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135028616763703500) (lf 1026919682630516788) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304224653501) (lf 108859637760070) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832345237) (lf 1116999920575774750) (lf 9445723865418042146884) (lf 14832345237)) (node (lf 1581121) (lf 11543511064) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 1144046258425413678) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195139) (lf 1071946878649925644) (lf 3195139) (lf 3195139))) (node (node (lf 11342766243) (lf 837765197531136046) (lf 11342766243) (lf 11342766243)) (node (lf 1679555) (lf 8486285986010308657180) (lf 1679555) (lf 1679555)) (node (lf 139104127590605) (lf 1135039060915486792) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408183) (lf 1071946878649925646) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764852231) (lf 3424627) (lf 9445723839029763080212) (lf 4764852231)) (node (lf 93696104730989123072213014) (lf 1144021520621748288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038163) (lf 9297996769550045495326) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 1112497969544347668) (lf 2023655) (lf 2023655))) (node (node (lf 14429642899) (lf 107213927710748) (lf 8191345250811324891172) (lf 14429642899)) (node (lf 11658900736126696718364) (lf 1117018065000661092) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 105784551419033653416149022) (lf 1035933478955040832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711704186634747966) (lf 140749501890640) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966579351) (lf 954870334661230632) (lf 8781650087062056714310) (lf 14966579351)) (node (lf 1630403) (lf 105559559241752) (lf 1630403) (lf 1630403)) (node (lf 1108016365720617126) (lf 954862083492184116) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211535) (lf 1153029265336860684) (lf 3211535) (lf 3211535))) (node (node (lf 7181131811) (lf 131954482987054) (lf 7181131811) (lf 7181131811)) (node (lf 15906611405) (lf 8412553052910864777244) (lf 15906611405) (lf 15906611405)) (node (lf 132507192090855) (lf 136355548954720) (lf 132507192090855) (lf 132507192090855)) (node (lf 3522881) (lf 108857020432398) (lf 3522881) (lf 3522881)))) (node (node (node (lf 147336437276676) (lf 3359103) (lf 8781496940485470027802) (lf 147336437276676)) (node (lf 1515577) (lf 1144024269602144328) (lf 1515577) (lf 1515577)) (node (lf 16644751560) (lf 94569275064360) (lf 16644751560) (lf 16644751560)) (node (lf 16980599003) (lf 90167940087844) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426501156891) (lf 1026927927893983260) (lf 8117459208518689669180) (lf 10404369013426501156891)) (node (lf 103915996946589) (lf 138554572243011) (lf 103915996946589) (lf 103915996946589)) (node (lf 1585320401457348688) (lf 125355869110368) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881518900173848766) (lf 122052099031052) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 55528894308389) (lf 1144021519011135528) (lf 8781650099156684619868) (lf 55528894308389)) (node (lf 1630279) (lf 6641539521041959993372) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 131953878368314) (lf 1925227) (lf 1925227)) (node (lf 3244315) (lf 1062971565098647564) (lf 3244315) (lf 3244315))) (node (node (lf 3154436111) (lf 1035926879670681652) (lf 3154436111) (lf 3154436111)) (node (lf 130856783569094) (lf 1080980469271134236) (lf 130856783569094) (lf 130856783569094)) (node (lf 16175186156) (lf 12012601356) (lf 16175186156) (lf 16175186156)) (node (lf 3195211) (lf 1071978764487606286) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 9445471637450629873684) (lf 1597573)) (node (lf 1482931) (lf 1035930178205564986) (lf 1482931) (lf 1482931)) (node (lf 64327672045637) (lf 9298275991627431346204) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 120958292295692) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 102263909990424) (lf 8191345245313766752282) (lf 14161240211)) (node (lf 4094124059) (lf 1035945571368353878) (lf 4094124059) (lf 4094124059)) (node (lf 68725987057755) (lf 1080990365681238056) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 990899676335603763) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129237020685) (lf 900806796221415454) (lf 8191246189211708604484) (lf 51129237020685)) (node (lf 8523341855) (lf 1134992876326060056) (lf 8523341855) (lf 8523341855)) (node (lf 64328208785445) (lf 900815589428756526) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304358904001) (lf 990876586591076364) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6641602578041397330052) (lf 126456924831846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 954857689472204828) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873125) (lf 1135039060378615872) (lf 132507057873125) (lf 132507057873125)) (node (lf 3178801) (lf 891797393312530446) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 8191246162823429537812) (lf 2483200005)) (node (lf 103915996881045) (lf 1026926277485690944) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 7822230222052832739358) (lf 16443416773) (lf 16443416773)) (node (lf 16980549845) (lf 12013142030) (lf 16980549845) (lf 16980549845))) (node (node (lf 810733704834072708) (lf 16107724824) (lf 9445615761434799013924) (lf 810733704834072708)) (node (lf 35738222026781) (lf 16107724896) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 1135006073687605300) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664395965) (lf 1062958375723958342) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1302559) (lf 1144021518340046878) (lf 9445795923012080205892) (lf 1302559)) (node (lf 8657575993) (lf 837768490630152216) (lf 8657575993) (lf 8657575993)) (node (lf 7449927779) (lf 837768493180338228) (lf 7449927779) (lf 7449927779)) (node (lf 3318163) (lf 103359462211596) (lf 3318163) (lf 3318163))) (node (node (lf 15503515811) (lf 900827139535339566) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 7084360458003596869660) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167116) (lf 1026937269984690260) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359035) (lf 103359462211598) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3408249) (lf 6936714446720102334490) (lf 1368199)) (node (lf 1515671) (lf 109960491696200) (lf 1515671) (lf 1515671)) (node (lf 14967038103) (lf 1080973872335487006) (lf 14967038103) (lf 14967038103)) (node (lf 17249018101) (lf 1153019920830693396) (lf 17249018101) (lf 17249018101))) (node (node (lf 963857191810515078) (lf 810733704162213916) (lf 8707863092075386617892) (lf 963857191810515078)) (node (lf 103916399665325) (lf 1144039662764933220) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612319) (lf 1144019870012129344) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985967) (lf 1112518865097424988) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12953313437) (lf 107213658783784) (lf 9445804931310846591046) (lf 12953313437)) (node (lf 55531042054213) (lf 1144024264971190296) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040425) (lf 1080989266974900276) (lf 6913040425) (lf 6913040425)) (node (lf 3326223) (lf 1062958370958917644) (lf 3326223) (lf 3326223))) (node (node (lf 163834346553378) (lf 1135014320159031342) (lf 163834346553378) (lf 163834346553378)) (node (lf 6376005711) (lf 9297996768450533867548) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 1144050653250650208) (lf 132507192058031) (lf 132507192058031)) (node (lf 3227973) (lf 1071965570347876366) (lf 3227973) (lf 3227973)))) (node (node (node (lf 25840603750407) (lf 3539327) (lf 8117450182627737239578) (lf 25840603750407)) (node (lf 8120639541) (lf 1026937272601968724) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 8412499016312405999656) (lf 8255152219) (lf 8255152219)) (node (lf 17114816699) (lf 1112511164757819428) (lf 17114816699) (lf 17114816699))) (node (node (lf 102814874558611) (lf 131951864864796) (lf 9445624781828193304636) (lf 102814874558611)) (node (lf 7084401006900703232156) (lf 1135043454868357240) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913040483) (lf 138550008840288) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841377) (lf 693635708220506124) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10773348927598900822020) (lf 107214464712756) (lf 9445804943405474496604) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 8486213928416270598172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893035) (lf 1135039059975962682) (lf 893035) (lf 893035)) (node (lf 3440925) (lf 1153051255569743884) (lf 3440925) (lf 3440925))) (node (node (lf 12752117926) (lf 1116991672963498036) (lf 12752117926) (lf 12752117926)) (node (lf 184723389923400) (lf 9371909845535072895004) (lf 184723389923400) (lf 184723389923400)) (node (lf 958547) (lf 135799618306060) (lf 958547) (lf 958547)) (node (lf 3178833) (lf 6051225691885624573972) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p41950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22bc0568235202e40443d586890a22214a509c27b042e284c5198a7b15662b140bb82cb04621eb43a08769242a033c551c0ad01c928ce509827b0e1a2a8c56c8177242a085c06780ad15c128be438876894270ef41e684b70032089c0148a33147628fc52881770946031490a80ad202d204e40987470ece0392429c74710a6180a4e7c813232923261e683bd15d91d0e4a3844d005a00a41e689cf08da1054330829504b2115413d8653079e0f141de802b00421d0c1c88a2f14264854457870711762324339861d0a1a16ac36186c515db04e425c4a1384b6096413d82170ca201d40678aed14f646e4551870701d22a4c3b386730e8e0ae43da8a13061a095a576c0cf042e194403a84050c6602b407387670ed21d1c3a088130f5a203c8ca823308520aec15e84f124022862517c651146628ec45184050c6602b406780e70ece1da43a387411026203c8ca84f108511d0e4e7846d0cc20a5412f825d04b6096422a827b044e085c4a3865300ea00ac00c8a2f034a0e8c2aa861105721d0c51988a3147e18cc05680cf02ee2b86073823512ab48a43b447438052006411380c504f611341e683c500ea25540678ae1247a13940ad8aed0e0e2a4c31980ad0e852bb61e6844d078a139453d8ab3159624a4056817709a64062570c27b042e03a45438ad10ed218cc05681770e821eb411a4a2f805600649208501073e14dc298819f0b7216bc57a9227148d273e14a825d04b6251c328844d0ca611541e2802d00420e2c91d80cf145e15944e78a43248215ac51f49cf878a0084016838b04ba2b844e7923f24822adc3838aeca48314042aa523f8ad62b743838ab295c32b842aa85010ad62b424e7c25d04b6096413d821700ea48f455b870d01d22ba43b386730e8e0ae437987b5143e178c18689cf035a095a91ec5db0aad28be5178a5f0e1a1c1c5388a6714ea19cc37985e3041626f291dc8a3242a22bc45387071176232433986f30bb6159445b52398fa248a643887aca42f19fc37a51b9835e06b454189c1246e2a1a4bac7470f6a095a4a3c653128e199414a825b08aa46e42358974a373008400c807295472a3c3868a329457280c38689e4928f0064010894714552a7e46486ff118928de01580210de61bd42f185db08be48a2515c6370c6a181c329845515362aac54b870d0dfe28dc5518aaf064e157c37985db153d25d651b8a970e1a1c1c5518aab155e19cc37985e3041627124b6c64f04ad25963d687410ed203924acc5370a6216bc0cf4743842e1c1c51580e5057a1dbc11987430f61255645792150e0e22ec46486730bb61bca4a3c46b00e5115603a896d0ca625a44ae91b9129a485c383863512ea1994339825904b609dc14886f50de60ae444889470986178c2ed894b042e25144b2830d0c9e06cc22a895908d2138c4aa890f015a033407291b184ae46c43b344558c9e033c12b87bb0e8620648ca845512aa0de42368950a37325744b4865300ea00ac01082950cca181c306861f0c6e18d431c863b12c225c44aa89470dfe085c4ba83270dea1bcc15c84c30bc6176c4a58965038a19ac32784ff04ea032c22f8959080a46e48ca52378382177c2ab52358ed6218c3e952338c6a1992917c0290042117c917523184ea115c917c15701bd48b6339861ca457037c13a5229838a09d2913c70d157548963a1876ea4472bfc9018a24a443138c0ad521f95820f341e28a4d23ce1c3432a921ea4230884908521f95fe19cc37886f30666139a90ec2210caa19fc30e521b933205dc4be5219843e0922126c21f0499485e4b8894d0e1a257290ac8af118a1c34451521395fe2c0c3808a4ca42319fc8c8520f8e1a2bfa906c57f0b31482e43c8812840b19cc3794203840609a4102520982de07123b2c84b0ec9481e2478106a40b054c0a8810b04420acc3078274848f087c12346cd8d9a181c3645203844219e415b520184420ac28ffc63f0d9514ee32b81bf0a12154a29ac5350c1214ea8fecd9d1be21c046f951fb9dee3fb40918fc2a3f304dc22384b8a3ef043c08f81191f163e7c0aa8097020d47d63218530a3e70f6c1f583e11fae3f941ab91f188ba0e2a41bc7e30ae21cfe39f8836907b20f43efc85b0fbd47be134834ca3db194422a51eb90c61ee28f4c3570719479e5818ac10e0e29328f2c22501aa464a8f1c1bd0aad47860e085010aa526764ce85631281477e01d91dd80f2476e10691d98e9621ac3d051d790d21e5239dc0790e9a1cec3ef8364a3ab14542cb51d3895e47463a791cf9096207a8e6c3510a3a010c1b2479b8e7e1e6a8e5c7e30f23209c3c851c9892218723cbc86b0f2d471e0fc8088a38b02248d1d1a30f2d470e24a83d0a38300ec8cf8078a37f16140fa81daa37b010c0e5851b02f946ee22991b98c0620548dbc87110a91f9e43487e6a36b15fc2cb51b384ae1eac8d8c8790f6946be3ca88690e9146b602b8088a35702241d581daa3531d243aac8690ea9469e4348772a34b1dd48d1c86b0ead468642088270ea1467e0be919d8e9a1e3642d878ca337145c2cb519984a609541a05197894618ac34d482f906220ba8cac40508a5464e32b81bd04e9464619682b8a31f0cb433f82b4832f061c0cb8034a31b07042ac518b9bd6157c65151898aba36d28c3c1bd0aa546160c1819100692d1613c82831689) (q (ReplayFast.packedGroup 6 0xa400c80c512221b342d9899c922301d44ac82dd05e6263446a8981122225f4924c0af248f12940769008a48b057c38787030392196c3448985148e29542d986730d921b0c17e863f08e6281c0b2524394aa1c3c565523f8fa648ee4318860a46b033c0668a97140e24a2911d21515961bf456252158e121c0c583505f95761c2457a4fff80ea405c7ff81191e012a4e03a90af20be04647944a8b8052006433986c70c7e190406241e98c7a1b1a0e4c15f03920ef41e684b7097225640b181e9242a264a0f4c02b00321c3c22a89850c8218f435d81a503d1256617a82fd152525360748895a44a2192127c21f049d07260af843d087210ec44a813903921ab49118165244e2a2c387894d148e295432a83330de6176c4ac4a8b82be489c4ae8acb0caa0ccc55d86f30bb62a2a913c7030e0a28ea911c15f05e60d0c4c98703134226bc32a86f30bb62672910c5e30405486e03a89478442251a800c6730d89225644a899320021a2490ad19115754006015801915da078c0f381a50b5e2aea44ac3cd077a1c24381845515da400408784bd00ea480c0158019237219cc3629215128222544c089a112fa067c05282c30b56486c8075215805600640f185b9034946e657d9191135d2bb610f828d049511565768454a003400425a88fd11aa46462d981e6a00300ac00c89ab15ea078c0f38e518b5e0692576c7030e1e29544c28a470ce616cc3624ae185de0be4549c9850e1e264a545c563156d25662b18a4283930f341de84bd0d12256417681c892b325743848970919327bc3848a028e8348a442f468988aa2b143858a3a88ab1c243878a508393158c2b481c90e122acc55d8959156d072657a8ad912b22ba20afc4550d1223244ff8a9303922b04460815f015a2a2c25a87408f5b1dc427b87451065057e560815f0e832bfc38681631499057e460813904f6085c25a8a8b08e618cc0af8935019a03943b487410f5a08d40ba8177134e2b542dc81e883932a4c22a8689119227fc13d83cd077a240c8c884b9097a10e421d88c1014a072457087ad0e821da407541c993fe029413d821700ea480c51282c31ca2400457682a314da119c55380cf01ca1d9c3b487470e821ed43d68257039208ba8c8c029003210f40634aed8aca15ac5788ae515aa2566280802b00322562549c68908aa23245498903158201d4014801915da058c526870d15fe19cc813813d0d8e110c062502785fa269a576c16323cd057e0af8aec952723044ff827b021e02945498ae10f5a1d043b480e5019e0334553893502c22bb68f38a078666281a570c2bb04f6085c117823302ea05dc31689a715aa2bfc2dc81e49527240c4ff807515260b3c16192229527240c4ff80750052006446080bf014a3c0c515d0010232409a464c68900ea28ac4818a93119204f417d82ed15fe29344fbc70d1581232654986891456240c464821f079a0ef40158019027212dc320824b049e0a348f38af10ce627dc3624a938d1228ac48181370d1228ac481813502c62a4a54fc6410d8d2a4e5608a4d23ce1c3457f86410ce61b1a543c7450fad28ae46480290032043c060810f11920f341de84b9145528ce0888f6e94571a244648a8b08aa01d446080a71456402478581cb022e2bc480b89a7204e07842fd4a2b894a2b02509c2f9134d279691a80e892db218c3b5494786420ac2464c647043e1a2422a8ac111922a9c32c8467081229b44a38a4d23ce1c3457f86730c3a15942b58ae50a022b524a3c4550d12232455388c1050e19645788ac10c8e087c14689e515fe1bfc5818327146e19fc5128a07126a033407487670e8e1ed44b686f70bb6178c57289d90c9e251a4b6c67f144a281c49a83170432184432c845d08be1bac2a8827515ca06ac4b64a0780ea036c91049e5851a191c10f802b0032281a464c68915e21a245608647043e1154015801911920a344f28b030dfe2bfc503c2ef0492092c21e86cd13ef16ac2d981a2928f0864143828d043e06b418a82570f6a1d1c3b389470496028c07249e5864e251c4e7c28d0699251e17589a691931134560821f149a479c90f870d15fe23042f189d9061e176c57281af0ce60a043288075019e03a43b387470f6a464412b821914491a2622a83c5005a00843298947089a1a243a188c908da18e41c589e90cca27bc12e82950aca27944fb87070aae27ec2ed8a0691931d0c34489470ca611544f789cf0c6e199414a89e514561c1c4fd8a070b5619cc36188c90d89273e3a189ef089a00b401483cd082a194c1e7802b13e6273c332825904b60a544f28a2b0e0e27ec50386730c3a1bcc2ed850c939f194c30386351456280c37f89fb140e0c9c37985db0abe27da45dc6530c6e490412e86648e87194c31d82910cc91a2601582270032194c3a186650c6e069431c86350c3e181c22a894714261a2445d8a8f14fe1bfc5438a93064e1bcc2ed855f150522ee22a89470ca61d0c332861f0c6e18d431c802b044e00640d2868914261834303802111762b6437f8ad115ba0c9c37986f50bb6178c0e2922f04e922ee1de83cd096e194c0bb827b044e00a400c80c5139e2a7c19386f31176157c2ed88b6939f085c32880cf015a08d480b87ab09e21d1c4e74689877a0f3425b802d00320dd413d8227042e19440148a7b15662b142028177018a) (ReplayFast.packedGroup 6 0x21863f4885b0eb11efe09c84bc8edf209443487fe8ed70fa402b807b08ab46a404341ef88aa057c910876f0f66246c1e683bd03de26dc4a28219058219ac14083410fa61f3c43188790ed61efc153886111b203b448a8a07138a12f44e38899094e033c7ba811101c92186910815d113224543ebc0cd01d107be105894b04320b04430890f11220a0c1a087d310c61ee40f781f31c961f5c12b4861879a0ef40ae84bd11a2257425381f31fe51f5e06688908edf25c410589dc8ccb1f5c3ec887488ab01c43b7802d10c2195414b86650c720ef400c863706ea1d0c22a8021078a00a42fc80c50bb60e3445b89f7137a229c4f480ad03e63e5a4fbc9f706be22cc4f980ad0736413a4fbd12f0732449245bca5914fe157454147af90c61eba3b7c8610caa0a5c33286370c72187c3a187b30bf201c42ed876f13ee0b04501476f916e1dbc3868a7115b2157457449f7941e28742ae8a1e916f229c45b855d11651dbe141923501d21dbc41887b114f627bc4ecc0ad046521864308aff13ee276250ac8790f7d276622a89d9005a00841e28a1503ea3ff42ed8feb00e229b41c683991fc1285622a81f313b1280e15d82bd140626ac4cec18f03c5246e186830f136d218655b82850f6601c4570886110ca218c41887d30ede246c44f88c5061a0b041a0491b8f6603a40679199133a03341608a15140e246a570c64b0cba18842fc8a710bb615845744ab7866e1a22555c1b903fe096c0e94aa7865e07fa549c1192005290e0de8554942700a400c80c091830c8c90a46c9814a09264b28232840b057c364820523ce291a102c6c902be0a4c124863d15ea2bc457d83cf078a00b401086550ce60c9c37a8205242a17b40de9241074647c2124c2490d92057c179801905de00ac0d382931182074a4ffc653246523061e783c504d209c40dc81bd0bda081457d923315e11b262fc82490d920bbc179815f05260f3c1e683c5005a00ac00c85fb0d561af42d581a703a609941348271037206f42f9850d0dea187422b816109cd1ed610c831701da192c14580cd15251b26364815f23ce092451288c104d20ccc57087b50caa0f341e285db247a28644d3c45d09cd23060af91e7144a19cc32a86c904920f3c1e683c5077a00b401580290de61bd42ed89ff09ce055c3da821f051e230413a84150866073c55547b5a3ce28943d98673134e0bfc2d981e503261ed24ffc15f23ce289433986550de6176c3648249140e05944d3c139244e1ed2460c6730caa087c32088c10c3a16ac28648c18ce6195410f864105f61874361850d097210e40ca85348f6b1ed43878a3f0ab6290a3dacab30ab62ada3a3c42f0c391b260af91e70492284c0af91e7134e2934512845513b20c3c12482bb13fe085c13c902702ca281c199921f154e1b242ed865105fe2b942d981e5036605d40c98ad50c6208c43d587470f6a095c06788c0a44f18f42d586c2934f057c8f3824905e6269a90ac1b903fd26be0148019017d115619885e3041306e4104424988aa1d0c0af8455043e0a3c320824b079a0ef41248673242a1b1a124c45502be087c14786410492063c4d752238c261b1a4d7c9af134e1c0c4c95215887a47ae09b84b888ab057c22a91e78ca60a5c9194b03866217b2523cabb15e21c3c523445582be1154545c07108f1289654591e688ab057c01580190c7e115425a86c70d9a183c3398a25242a2a2c1498afb0b5616cc0d3834d04d2074a57dcabb0e062bea512cb0302bd115631f80752406057c22a8a250ce61b148f5921595e216cc4d351eb8caa2c0a512c15f144a479c8dcc65316070a5c3324a2582be0a4c5128af58ca61992512c293079a0f1403a8ac1144a27fc4818b0305860d34192893509d6133c076907288ab18fc22a86c70d9a19cc57a445588aa19cc35491b903ce264a8dcc70303ce26ba22ac63f08aa1b148f58af595ea1c0c8dc51eb82be417e1498fff864e0d3222aca8b0ce61b1422a8af5957616cc4c94aab8c820932549c14d04ae47ac3c34a8ba44e490a51bc1211e3d1ece19686c88e8b1d143d94233842e08ca50cc6550ce61bc24fdc85f12d321c44074959843e0bbc14686410495244632b924091932bd43858a468d9301d410ac2210cfe0ae20e4c1e7005600642d781a503c5057e0af802b0032072410a895d115e264c1448911246a1b24344905f064e48844e381ad1192079c0f1834d0b5e0a340d248c9958a1884344864b05760bac17882db119223c450c8217014a0c548d982328d93264c48888af12ba00ac01480190ce62aec2d986c90d862b844ac863d13de23c405f81a5156602940bb8ffe9223488c565922712222aea10ac1c902be1c24381924512d2085490a89af05e646e24b4c971128225a4488c2f30b661b3210ad245064e057c384864b00ea0a2448889ab20be231491089dd035a267410a80e90ece1d1c3da8257062a289c11082db0561085603a8215042e08644648a2705d60ac24cec0cf019a2aac5038938922349140e4807500560064339891113420bcc90d86cd15161b1c09e8a230b72190447e81a515a227ec16181771525244692283270caa19cc37981c902be196c2ed891108e618fc36382f31339244692283270caa19cc37985db0392057c0108019140e28dc488924b88ce01ca51bc3270caa087c1468a369223))) (q (ReplayFast.packedGroup 6 0x3e2931d23b1059205e431881685670884159484180f61d4441388410756475292cc4890979495e1e8923d8b22163c30e4773a47a1dcc92c83e324ad49668a386952285495e7ee86951fb11dce91e925724c61dcc846d14507da3f5a3b9c68707be3d74941848f24b2423403d874910d21dcc943903f026e10f4260528787524a16048829f01f14a0e34383a9097a12dc0878137025a105c03d903f25064232931c6870752122425e84b7021e04dc096841724c63d6481d92852111498e24483db07c60f847ee8ef11fbe3e7c7c5868f00f63f843a491fb10d204fc931528580f64a0e01c80910e921d34434885b0ee61d8c07c82c50165495e1e9928324ae451c9428f58a4af0eac1ef8f5d22aa495c88f528387a60eac94191471eb2446c92bc03d24ad4a1688d803d0756495e92b8078a5070f8c7ee83e107c60ee491e868707b61a3c7ef8fe123f61b940ae816109ca12ec940c4690e5949fe0f381a2a4fb0d5402483a506e149ee517914907d64512517c3e107be455a407ca2f101d495e3a888271082475291ed23d24ae43d293cc1f3010949de01883d0a4eb1bbc2755257a47a495a939c6e50bdd49c6467816111c949be0f38ba8a4db18d436552578756451c7ac92571c92208408b811d007a450c844903b2236123c8fcc3d323f149ae33c82b2a4d30d6c30e526783e63f5a932c1f3041d498e3b9894aa4c313c4257525f844e060292ec2930699496e8eb883892970ea44a552599eba045c84652578756451c1c68f588f8f212c3e347538f9a1d4a91ec3ab07c648f47ee8fbd0b322104413875107c60f7c7ed81551f3e3bc492ac11700f5494e21c84b8a4a31e8410747958f2a21a43cf481d90d62072927c48923f5493624484eaa47b0eac91e85991082209c3a883e31de23ef4724807b1042045c01c810f1fb23e7c7c5924380ea025c903523d87c63f72909c097092a041a8fbc403204f084c76dc7a7100d39261d58e7c92370ee41da88378cb2195427243f9906e0d921b5c91b06d60f4c8fb8e4907f20f841f183b9076e0ed476d8ef508ba0e7c27384e5071248f42ed815d08e22fb422081111f1d246e1b583d323ee0f7c1f18fec86d747dc724836b204e0f7c1f083e307560ea47e78eef00c20f641dc83b7076a117427384e5072204fc0ab815502b2195476d8fd11c6e3e7437585490a9e09d490985310c3a10bc20a8473003600bc04c8743052e06947c48fab0222145c48d8596a42710ec330847291a3044446851f79c920dac1ef83f907c20f8c27a921307720edc1da8efd1ffa3fe422e839f09ce13941c481550bb63e9c08c815d17d939261b583dd07c63f247f083d309ea3f621b5d02707ba0f8c1d5836b1c92490c1e991f7249a3f747ec88211de149361ee924587c63ef28fbc3dd07c20f8c1d592451de249341dc83bd23ee01ea926cfdf1fba0ee41da86e509ca1d444138841076e16642cb86870a1e0d243968469156d49161e983dd07c63f62921ce4907ba0f8c7e4477990961de2920c07b0e9221a43b9829f01ed48f60aa8fa2a3f71b942754e4986d6409c1f083e31c9247ea91cc04900e51a9e35386b30c3948d603083a123d148ce0ff85f2a41f072c8ef51fb87720ed422e84e50dca3b6e7e983d31fe139261f083e307720edc1da849d07b211741cf84e507120e2c32a86e50dd2070c0318e4904ea198c23b491b9072210443488270ee61d4448d4e7d9db601e21b5d02707ba0f7c1fc83e107c60eac1d4920f06d601847ed4e5b888203021b5c36b1fb5208634a8123071b16648d0807a86d70f4c1db83b5073e0e2c1c6865908b2118472d841706d611a4220843f1cfa15242a7921f0c3a1b7c913872d0d0e1a9c8fd8ff51fda12c42cc8ae51041489e1a2834b04e9487e1db83bd230308941118034a22701dc76dd1a10b3139f67bc91772302416401c811f00ee1d4c3e6882309621a1c34a9113069217dc3994e5b9fee0edc1da839f0716118422c8659071a0f4c1de85490a9e487c11282231c463b6c7708035009e013473e8e5b0a2e047c725521fa43e11e4331865f04ea18747f68345244e1cbc35381e719c9489e7fa83bb07721c8434282ab1f86079c34a8ce6a43f1b7c30e865f08f1485e0e38212a42b1ccc2f1872ca04f0f7c1f183d51f9e48541ea83dd07c6409c22e8fc8a42b0f5c1ea83e31f9a484e1f184f51fa91e9e41387a6a41f0f7c1f18fcea04f0f541f083e307720ed427286e51fa5226601e88989c9700e403e8b07a342165a572c827108113b6027837289d313b41e084e895c317842ec83d09583195419692168deb195437a4ab780920e941b94a5580ea0ac611082b0847308e405f4a51a4262adc52886fd14a92ade382870b160d23264648af092e305ac8e0468992e21a249078ac09507097c12d815a94e309bc134815a94db1d4c2bf87cd0ffb1ff41d94a598fba2002526c7530f9a2022158c32b0561287e0ff81c10bd1283e3ab8a0790d620ea102c6fb0409242e91c823291e323c437f890a940711dc238871b13ef18e48dc42a7843203b415349e984320a9a4e2c7cf10ef21e443b49718d1229324aec485028a03d24a5c09101e925164488078923701dc00180f48fbb21ac3ee490f907a0d92468c09100ee03d445bd1a70e91226644c8076914f10f425c489986c622463a987cd0fc9) (q (ReplayFast.packedGroup 6 0x1ff40068878a59f18dc28085328d1711ec23e8859220506be0409101220a441c2bc868b027e06bc0fc807900f6022c003875723e3281c3fa84a10b313a3602592ce9d1321342e841af9d123a340d7468ba20a441c2bc808122023a2474681f9035e01e403d8001000e043c04491f90eae440c23e87f4835f07e42bc87510e9247c457287a7109a1d542cc820d041e020c2e8808901161a3434581af06220a0436c80530f6e21ea956c5430701484e1c085d10fd721343f551f98232047c8379213204921c604b810681033efc438813f255a0eac1d48081220a0fb48818155091241bc434902523f243ac01e92e500f121c64388fbea5cb1d4457285990d0e49641e991d521d521c643892aca5c715fc3dc52e1890a21a296fc3f307154ab69568fbea5bb07d465552db8afe077295ec6650d354ab67458e8f257a4ab496cc13f0e921d5490252d7812e0302956ce8b1d1e4ab43ab874b257b01e401b8039007a00ec81290eb215a111c1e991f9088a0dd4245848d0a4e1872956c08103e6022400080790ea21e9c107927b866e059293ac07900020222935c13f240b07cc04551fb8afe47ce0f981dca3e31d243aa8751109a15e40fc80830112022c268800d0f71465633f832d056546260fc91ac929705144ae8009010d0e9e01780be810715e40fc85d2810304dc812812d20de024401c810f220a01f43a887490f4e469c8c483a70756252c725850f0a2e42b47df8047010602041068735038e059c93f51899f7e043c8828137204a00e403e87490eaa1d443cd8a2f8afe07cc468c0890016076a441c755110307cc8d6487983e60222438c3db07d20fb487a91030912269a437c07524090fe61a883f88ee7183c3b9486b87de47ca39dc03d0e7521a601c88d090c70f74956485b86a24af242cc3f523f5215e1fa927490ab0fc48f8436386a20d8a1b3c35106cd0d861a8836086cb0d441b244538ca2114a428c65123291976325865c8db3193436c46db8c9a1b6a36ac64d0da91b7632686dc8daf193436b438386a60e0a1bec35306f90e061a983809097156c8c4422f842e08ba118c217046108d610b823486ff0d4c1bf4831844249aa3fbd27b0fb30f7451747718fb21dc23e6c8630fed1ede43187b68f971f343e5479d8f9a1e723c9c7cd0f251df63e6877c8ebf1f343af47f590d61fd239bc86b0e6d1e2e435878a903320c440c4811906220423f8c8310fe11e0641887808fdf21443f7484590e22152413c87110dd1f0643887c08f0721e43c14825904e220a3e4c8270f91202e42588808e73216c39c47e990b61fa23dcc8690f711cd643487348ff721a442247f990d22092301c8590c051fde42b8602880f202c20343b38ff20eca3fac7f707651eee3fd83b28f731fd41d942578f76095a3dbc7b904ad1cf63db8256802b1cf400a47378e6e005239cc73900291cd639a8014a35b0fa48d652d580920dc255bc355156d290e32b8a4289db0d5427652378cae48da82fc71f20bd481e03a9206a3c3195c8f051e38cae478a084c0750211041603a8104821701d4085410d80ea04321c8c35707210e261ab83888de319543784b45850a2d1215cc22105710ade11082b68df3195437c46f38caa1bca083c075020d10561ac841486df0d541b746f78caa1bda050c2250141092e10f824a8aab195c2aa518d8cae46322acc6570ab1154632b8550a30f195c8c345538cae154a2abc6570aad0e3e1ab838e87170d5c1c5450d86b614321b6c35506d90dd61aa837486e70d541b9437186aa0dc20b9c22302e5119632c8464888b0d5422252d38e42479a0afc6fb02bd4b4620b84b8a59f09d411d80bea4a7123c9294445809e0f4c222852f06e94b361f983d0a5531234954528d86a24a32929c3d324a54b2e1f889a6a593145c962484d904e2132963c3d306aa10e41ba52c58afe392a961c6d30ba54b0602483d306aa10e41d2836ea57f012c0d152bd807a147439d52bb80ba017c13a52b98a1e167295bc3f50912139a95ac83d0b2d4ac61ca803d25620ffa959c0390076403a958c801255f1d2c03b52ad87320ffa8dbc695095d06a612b8603236e1eda0d0c1a9003a0682955c28d017d4aa6245861ca4f749ec1f283e722d54a9e3cd877a8f7b095c3ec87bca4db1cbc93687308eeb21ac3ba52a5805e03123a5c86b0e954a8e1ac83d0a54343b434690f2a42701d4909518f8442463a94fca3d14ae1c0c527481f903e212c3f04f21a53e3dbc08d8f20a53f045c091909ea53b19f437a529b8d2a166294cd1d90425493e8ec820ea4871b34920c1e71a1d0ad6110832b056925ee4a18987041625ea3b9c6110b2215542f9438d8ee60fa41ee8fbf0ee60fa41f283dd1fca0e340aa8fa12482045c779524187ba0fa41f28fe502aa3e8409f92411de50e363b983e907ba0e34779810f022e04740918fa11f1a490c7f1438d8ee60fa41ee8fe707ce3fa41f28fe51de60eac1c688211fc50e361ed83ab249e0e347f55241875249023d4c7cd0f510e36347838ca52f102430e485590aa180a94ac0f9001e077a949c29f21394a4601281a2a51f00940cf478990621e22946c03d0a2a1cea945c4ad248b2074400483b907621ac40047738ee6491487a476190d61d82487d1d50a2a243a944c83923a91fb643187ec8ec7216c3b15287807201047a552838122) (ReplayFast.packedGroup 6 0x10c28d91bd23960d929f9c7990f1a46f29f8c57f121f0d4448753ef804601ca8e2c3e923894fb62c485eea7d71d7c3fe53d38c8a4f4a0bec16b02f94fa60e881cf230a4f9e04a82749d133a243dd5319a63203e29f2c44101894f060b5804327814d861f39360a7c7008c06253e18a0218729efc49309224ee296cc57f25b2165a9eec7bd10cd4f6e021851d06cd4f6602b83e9010d4f5e230838aa7ab1d0c23953d3833648629e8c4412765495e1f99256a79f07e404553cd83e607629e5c57f03b54f260308357074621528e3c3ef238d220e99888830fb54f1e0fc91ad0eb21fa495653c5a6621f6c3aa9188a78709bc10053c1a692472c8de53bf897a12e431f86750c394ef633f832d0de54cc60209330a777126424b93b98a4614a430e53b78fce4ab29dac43927670e7c1b753a38af2165a98bc04906aa0f5496a836f0a464c5c9d19314a7630fac3dc53af8afe47529d6c4150c394eae1af8a40a75311440d453a7801646fa9d2c4ed2472065406153a389320f429d0c489096d4e7e0c68034a73b121407a539b8b0a076a96dc29b25b520562028453085225a440a539987aa4bda9cbc04d272b0f54220836ea72714bc96a5391804a06929c7c57f03be46bc03d50eb86ae43aa9c6c04500e54e260328274a6fb025c9bbc045087a030293dc32b0565470e22b8414a2030e5c88051a9810e46a403b519f8b12440e03a91c2a20300f428a90f5a6fa01da152d3610ead0a8e15182a5035143ae2c492cca15b2244203502583f241ba79fc14510d1084614981d281033cfc9c490eb233e02048128211271a42b2837c3ed028a022a7dfc075012e02fc0c28034842300f428d81cb26fe01e43a8874d0f221f7c92f836681033efc79f938921d600f41a89377233e0204880811f269e01dc1cb87510e921d3487a87a70eaa1f7c1ab806110aa101c881856b07da07cc0458211027e49ea040cfbf1e7e4e24875803d233e02041eb938d215a146c0e591c100f2002c3a4874d0eaa1f7c83792d106cd4e367df8f3f271243ac9bb804703e64dd487a806100e6071c01e91dca71702fc32380c0a7133cfc0409377267642b49c3c3d5270b4b542879383839625c29c0c3e70a860df29bbc3a326ed4dfe01e851b00f24df64488364a6f716349bcc58b0c394dde7df8f3f074a43ac87a9375807a4dce0f99371a6b646b29b7c0bf01824db63239218a6d70244088895ca6d3067c0d1852b04954d9e1c081ed0a7a17b2745c58502d63a2a92fc41706be497c0615365a55218742c683d0a6c70d541ea83d0a6c316143fa535f88b2105299dc3d5267541be244848f220641bc9a6c3ed26994d7604c8414a57f00bc0d14861a57e092a064c38110c246b2061c0c90036030a9add3570ead4d664a28362a6af1d2c03c53558d5218729a9c4970c394a8e35d86a925524a8c30e5351865220c29a7c11f0842226272dc04d1cb54d360a28086a58f013c29692c6a6970a5c0e95349872e4cda8cfd19f1f7d4d1e2e8884710921e5c3f491bf266b002c1c0519f9e7e043c040933521ea07cc8cf90eb007a01f43a887a70f224d1402390ad02d646f29a2c061074601cc0e3820ca6871abc30e534187ae4cfe35a85bea33f0f541d0933d25aa42b4287803b02d6072c8cf807c91a31d443a4879b0eaa234299ec3d507424cee29692d4a67300ec0b5807d235e46fa99bc51b06c94cd679f9333821e4cba998c42106c54cbe440932d8eae1d2c03d5303a6060222995c74900f94ca6027852d06e94c9e39987310ce61be2992c32d0cfe1be2991c8450ed14c862808552a63f1c5436352ad87ce4ab298ec3b50786170a98dc44106e94c663bc83b2a62f16342c59315886210fc30e5313890203e23f2c7e526231d4c03b530f88c2037a97bc04908824bda986c63f0d8d02060408f3e810b002c042528980824a22985c6e509c94c26048811501e9036606a80d900694c1e3aa80868eb71d6c043530582a6042c41884bca607468c0ed53018c86112a97fc68d0b394bf62ca84b0a5f705ac0ed51c387ea470a97cc6430a654bde1d2836ea5eb00fc0c080b30a1e105c1ba52f380c200d2978c68d0b314bbe22e8388a5db07cc975875701114bae3cb857f03e61fd400981daa3f715fc3fa51c583e647148fd52d98f7220e2883d10703b54a262cb883d080d49e63dc9288a3f3076c00691078f3a1ff2882c11900f53a3e09488709d1707f40ed408181023efa420c74900f50e0e2f984e9035f14f42268382810302048809105035e0ea41f69103108204fc0aa906f023201ec3a48755234e03d4004927890830fb4881884100f6043c8fc484187560fbc88383e921ea0fb4881875115ca16642cb868d0a1e442442c868b077241bc08c88410a2e43ac856804f07420dc20d7c08122023a2c74781af25b24b9c812804500f201ec01e803b021e046487590ad20de0d5403a815302a2025c746805f25d305bc01a4449890203da0d7c08122023a2c74781af25ce4094022807900f600f401d810f023243ac856906f06aa01d404b8871020a03041dc8683092e112430e81710a4e00d40348370a5cf047c01c807ca5cb04a496b41afa20a1d44572920d220a15fc0d7452f8a4e14bc30e468b892a2162203c42106cd024e20d844f0126101a0d7c081220206bc882868d22121a2c3a487550ea6)))) (q (q (ReplayFast.packedGroup 6 0x420c11f80971af55036a0683fa9b0f1c1c6c35291802e4a42a9dc5d1109f1e74427553980c247a28edc5010aa121a69e49138875f07e48ed807a85ab1a4416a43ad890221a2008c3ad00220ebca9a829f0ef654de3cd81deaa6b0a7c08d80f8aa67026c0a88106848f0a3c1235531847e067aa97c13506920c22a96c1cf02de067aa95c095018954a608c80f4aa4f474403d55258a56149430e5523a8e24b9aa90c4ef07be10021b5c3ff06d6100aa8fc3490bf154761f083df227550761dc941caa3701241b9551985e61b32a8bc3e1080149de03a8499055a49daa3dc3e928f554562c483d728564a741e8551390f61b62a56c39b295a530a9b3c0570eaa1f9c9b38088aa23068c0d0817104821872a46c03d06c551ee3f3875500ae51ec043844d29195436a86904ca5a3043c968550fa366510a988c4af10474c44411550d87c63e5242ac357073e2152a85c35710a9542635b85c0a8131224551c3d7281110b613e8aa284a7034442840eb894618ac21640e381d6094c07155078cd21b52a82c27f0cb94e260319388aa0700e403b9501949a528aa7fc22d172d53de08b894aa9e700bc00e80c4a54b012c95281a6900b20141fe52cd86ae4b3293dc7a724c949de93b810a9ff7005c9c847418e8208d21bac3d306e92f4e1f194ea978b1aec358863f0c6a2f14087813720ba3dfc01c807d0e921f9c23c94f71ff52f1635f86bb0d62445c320863f018641745e2811d1efd2f1635d86b10c7e1904a7986bf0c7a181c5e994f30c8218f431a8bc5179615a45c34bd3a22e030c82e822d21ca011c0d2802f17a6123c853c10b24f6041a5e9d117214e0adc14f8bd3015a2c52a7ec04b018a53ee01781a4a9e71afc358863d0c7e1aec32094f2a9f301241ba54f787260e8c239915d089a53d61f4947aa9e7445c038806d06e644fc7bf94f3021e0474061905ca9e73dfc8b88ffb07c653c601e807729df1d2ca76c80129d70e6c1ff54e9891e3a3aa73c11d00f9539609d80c2a9c7189432e54e1a9c23eac28a8fb4a9c3146c28b8fd0999b05bc1e383cd008e017c01a4cad995a33345cb82bd1735333665682bf058632ba661c21f199a538465f82c7172d32b65cc8cad0592330aa70cccd058a0b0c5d64ccd8442087c6668cad059e2e62a67c221043e533aa6fd4df19de18b465954df8c6618ac65f54dd82720c12a6dd4db19ba32fc15e8ccca9b7536c66182c5195d536e16082cb195953661ef8fb2a9af00f403c54d587c60222a69c13929a31ae425d54cf82720d2435c8302a99b072c64d54b1a9620f7c1ff54cb8ffe0ffaa64c7ff0801252e8d3875507da252aa63c74b10020ffaa62c1cb045a0602a61c51507360d92a60c5f5285d510614580ad28811dde3c68776a55f41bca4e875700064abaa5fcee901223b9a87ac03d21e952f606b8034a9771d1430154b989962142a5bc877105152d602381ea811b015c1f4808c97af304c5e282c517ad52ce89481451f9552c67e794af87c60ffaa56ca5907fd52ae0208362a9530ffc0209468a92f2f0c5ea82c51811524ea4b9492a94f0f2c1dc85f50b7d52963a28874982b158c60a5359807a4d62a51c3dd07fd52861e583c1293f195c32a85e89af7012c05f473b86a21cea6afcde91af60b146af549da0de526e8d2895ca933391c8d68ebea92f525c651856b1bcd525e2b685671935525695d8072a927323c6d685691b695246232838508f1523e2bc83e10f71523609f84e6a917046424080f4a9131d2ca335487823e4b9c8e884aca90b1204257548388fa0f7c3fa5481949a5192a3fc469071551f63a687df06c6105c25d44c180ae0e0225dc4bb07721302042c1f3041e1e843cf87970eaa02149e5546d8e961d54a368076a40f04b4903547b80ae0dfaa3cc49502aa139aa3bc3eb0b0a4b0a984c481261151d640f84b08f971f2c4115473903e12b2a38ca4d08014c169828106a8df1d443ae807928db0004043546b8afe077aa34ca5906c5519e08c9465807a01daa31c3a300e551864b282348b931d0c0cf45c18b820eec2e4545f8bbe07042a9545d8372074aa2dc0e909f651663b88832a8af033c13e80e50ece1da4905922908a617fc1195455892a0422a29c6750cee0f42a28c5370a664e56026839f2729513e18e86d6a89b005c01281a6a89707d40ee5449872a0ff2a02c03b0a2e5012a23c66f13d1511633486d6a88718ac14182cb13b15106312889581ca225432e543f8e0250f61898340a8770c441a0543995c21bcaa1bc0cd15450ad607e82b4a86b1e0c3b3543387be0fec3b784d4a47f1c2c142865d247e0d02a18c3e307fe2024044542f8b121712a16c6730de9498623e9260a7d7051424293eb010d50ae24483f507a150a601d8078a84f0f841ff5425901246b2a11c4ef07f51be619986f8a84313d41fd541f8f7220e42cc541d8796170aa0dc12d091e12e2a0cc2790351505e217843b26f54c2e1fa930aa82b1e5c3a5857f0fea01ec03c80ef000a077a1d9c3b32827473c25554118252055443853798b92170c33a9378a81f10d430e5307a60e1ffa404c75f101150363dc87fe8f271e4c421540b8dca13a2a04c6b5096d501e3f48802a80b165c8d0d1a100f1500e5268078a80312043fa53ff807201e29fec20d01164fee3aa879ea7f3002c9e5525786ae495a9fbc16b27eb) (q (ReplayFast.packedGroup 6 0x201c39f849d25ae43fc03083f307424cf42fd923923d2445c3668a691f8e071c29e8db707c615c403d859523e14b5e4408fc6a0f31d2c7a492e7205a01143ee946528ce52340879079082e4b5a98cc09125d307e4a4e5269a74e471a517c7ff0eaa20043cb8a2ea4374fe443c51aba3f620028c8c3df28452b7620b935895b30f4456ac35924d11e8e1d483fc8f1b07d40be820d0f1a1e8a568c35308fa0f943dc4ab3809a4c6a54dc495282129fe3aa887894ab11f42584805895a0f7c8e78804947f005c42a4a1f87aa4ca250ec0492765282e1e993b493e707cc1f183ff2862200400587972795279622e847093c707cc8d549cb88fa4ec24ccc39925590236048808c8be30b9c9a845eb8be20f0c2f5492d853e161498c48b3812e0412453c35700ca4ba23e7c45f09cd1b6e1b4853107ae112a332c6690cca50fa36bc631046519be266825283df07bc4cc43ad8516538a0f7c3ad15b207bc15d88a683df07bc4968a3f0df61b6c50e830d11661f3c43b89e315ba19bc36b85cb040607d44e549e3875a2b640f7871715a1267621e824a92c30b74901492d83de0eb456c872515a122ce18683ad15b207bc37d8341050a2b543908ad08db70eb456c8a0b13310eb60f783ad0db628fc38f8ad08db70eb40f786db0e362b4236dc3ad0f66287418682c1247e2b521d6c3ad147e24b44e588b305760b0436d492d875a28fc4b088b3133a2662459c3ad147e24b414188b2925b24b41d68a3f287e2b72496c1ef075a1a1c3968ab315ba28fc18987cf125a21dc53f958308d2132c54d499d85760b2c4ce89f2925b2b741d68a3f062619a40f786fb0f9e1f4443b88272b06465c26782bb058224b452a8a1c92c30eb451f820b12c10eb64f183ad1395278e56e866903de1bec03a88c1064625844f2872715aa080c0ff86210512172c137865d10ba21dc36b86d5063e130c4f149e586460f3c1e28a1f04050eb656e8ad10cd207bc3938ad50c420eb247ac0db02b50eb60f7872715aa1bec0fa944f10f648ec32e828b116507be1d6820515b207bc56e86ff156507be1d6820502be1ecc50e81ef118223d44e549c583e63e3a47acad9079a0ef403a816302c223d44968ab3097a03b44d3c4a703e63e8a0f7c3ad040a28fc0f78ad0875b0f3403a83c5075a0aec4d389cb03e63e9c14f8a1d0f66295456e892d156613ac2678ff8934f26641d682bb03c600ac00c9569143a269c51f88c10646273c0d249a785760b0456c88a7a3222b4236dd56914390eb645380750db63bf47d389a7138a23d409c81351fe60eb47cb49c580ea3e9c77e80190052043cac48119018210f47f946db83e6272c36d892d134f229c4cc80751166228c51f921b02c60bac50e88f513e626bc07680a52019228e066828313ca50ea36dc20300ea2a9c197826f0372056c4b084c30b96058451f88a315a2178c56e83130682271436d48a7879a0ef403a90791e92269c0ae88f50232044488888a72059269e7e3807520f207cc4e59569143a3d241e683c5125a03b4abf932f134e43fa90dc2db2435566e3a88078ab3328543d555978c5a08caacac2850c420b043359593868219963328698ab230a34ac7c6412431563684a8111208d562e09c9576aa0b189ca82558980ea3e9c77e81111f2d55a603a9568ab0f19ac4f4558586621bdaac1c7012b0319a436c49b9937208c2abfcfc7028a4452513c3290bdd282e03a82e72405278e0ad892c937348a43e8834093670aec03a89e324020ca44dc89b3059627724f1c9e3141524560a2891493c7278c1658a26aafb475c8d381dd03b20ec400780f8aaf7197434d882710bd55e6404906ea33b00f403c889127b505fe8ce817ea47f188491f5529838e0e4c03948b7890254a445b807aaaef1ae425e4afb95f62bc2abac28f0c8a065412648a3850e0a0445155739372058c46c557180a601543db556fa36203a2ab6c29104954d9e148863b24312b161f493668f8f1f1c3a74a7b8c8e02ec57648eb91d62b142548a7aaad70f341de84b8aad30ca490055678d821712962c1f310f2022c00580ed03b12a3e08f92c491d723ac25284a7151d23ae47584a3120d55962bf9112924b132c26789249fff0a5438e8ffeaa7b084c8ec807aaa6b1ba40ac84eaa96318dc8dc408d828a25748d2808ca40b120414f9535254e512a756c1bd03a521a6895953d10d23ab424485f707ea3f449e4956522413ab68958f532a7a21a489c8ead0e921ffc03d93ff080252c4087903509e60e4c89f843d08f21c8425d4eada27244ac7a98fd12a7a21a42fb8eab1d5a1d54ab3874b10021004a5884f3072644fc431912100c20fcc8f4838b0a9e11849139205027e05140b2812d2105559e0f99274aacb0e64431947b0ffd54f61f18fd090d344ac8998f532a7a21a489095639fa255860f99424aa7b1004a918801206a1d2ca14807b2176043c08c81232a79557e9e49120aabb011c11b81d1033d5096a128862aab70834140820e90d313bc4345559824601eaaabc16b237d555635f861caaa713d4a91555188c2153c13a54cb8eaa532aaa7c1f327f721e49fd820caa9b121427984d6aa97187491e835b285555261e485f285ab0cf416a544b8b0a512aaa3c6a50c3955160f9820ca5df0fc4977554380ae4ab2aa0c4812a69491692284aeaa7f043c03d553da1e2) (ReplayFast.packedGroup 6 0x5a6609b84bb02ca56240615697812a1192b30c43d2cc15a5608f868d22255a4e1798164ab9f0f94ae75691a7ee4342b47c51b27055a3628a83970e755a2e1ad817100695a2610f80c4ad0f00f4afec0792bfa1d42b42c3972291120e2c184830f715a0e2b48c0ead0318f429c567f88121192a5bc6d9296e13e2b3ec43d08f159ee160820eacf304e425d567788b61872aa3c28d04e92f165e29546aceb1d343ef961aa9470f74a515673807a52b2b38c3dd29df00f4a51d4ef00f1500ea0194a2acdf0facae7566d8912215aa25c29f28953a262a18e88acd7003c883481f89de4cc440f8481084204542564c8d83963232b34c6950b39599e0fa858502d6441a744c5851d11599614f8d6eacc71fd442345718a8615c2b30c1370181597e09a823f018559761ef847d23564642b2dc6450495596641d859cacaf0c8c1a656558ca611dab29d58f018508061918200aca31a1c25d564fa37e1e54b1a564d855209d2b25c02f1af546ee20f8419237549e62bf9278ac930c9c37b56438866590ab01c43d2c05552e35286b12a951a0634082b6ac8f12dc2348728ac8b0a7c0899282ac8702648e1564182e21432b1fc457261558f640087dd2c3558ee2bc8598ac730334a3056378a1e0d82b1ac1f5041d58ce20281a8ac630bdc0d2562f8902523a9e1c26b278558b63f18ae50b3958ae41c800523ae4f2a496c485125958a604d8034ac4f087c11181a4ac4b064c6d65623808252b2b10c5150b39571602084212b89587e3b280b0ac3b1b94398561b80864cdab0cc045012a030252cc86314b24d22af0c5432bc1585e0e881cf04e95856097810a85a70cf434782d2ac2708ec6bd560d812a037a97dc57f25f529ee28a857f2c1a001453d5611909a5782b07c515008652b41d58a7aac1b4ebc92d93caac1720ec9d7560986520802af0c5852bc1581e271872cabdb011c0e895ecac0b00bc0cf5603847e5392b00c39b072e3ae2affcae52369577e1cd95deabfb2b949d755fb872e3ad2afcc7930b3557de0fa85d2abeb2b9497f55f3801e02caaf5c57f2bd557c6a4787feabdf026c08655ebabd6578aaf6c23b033d57ae92d92faabd3281c3d055e7812e04bc6bd55e5891e0422af1c51d0b2d57860fa85d0abbf0e5c7ac46bfa73e12e435f92a8abbb4e7c35892a8a73f12f425d843b255106760ce939ea57f006c95f55db843e088c0d355d9807a04644118481023212ba851c3b90796171283bd077022e048c8515077a0ee04648875473884251cc998489180fa22441b1537d807a045c14f937d00f9575ea0183feabab138c23955d38cae0e429cdc16b27354d961eb9364aba30f5c2df83cb096d55fe1da957eab9f12143dc53b188fa16149d855cd87c20f748a855cb890211f484b550d844a088408551af87c2543288ac0d51af538f688a8e3d007a01e43a58801235e0eaca75553f872a528a1fec4f307f904ce09986c107ae572a3e3c6c1027200f4a9f807885a301f43e382d0ab97123c25e535389324d4a4a2c94506cd57261cd8402ab8f1d2cade55c586c6570e52c8402a35f086410d803d235d57061dc95bf8796171aadec8012a4156ee0a988a71d1956e6a388076ab6f116430e55b5803e00cc0cf55b3846e0682ad8c3b50786171aad7c645243156b609582b8ab57181c3088536ab53196406d8274ab4f0c0407e8308ab4b1adca1655a38a365042ad0c3d70d8204e492c52c387d64b0aacfc39706c937be2a186d31bdd2b4656887feab3b0d9452c9190ab3708fc0d046658e021992a62c03f2989518613e9460a7d70fb49f5527587c649d245bc119116d56563859594ab230184a314f3f890a3cfaa1bc27d286d471602b91c481270d4c049486b87ce21aa475c10f11d500460098010ab070104a73534980864d229a7c351269d101e0208406aa570114a95552d808e54b2a23c3132b0513061f484c0a7a30c64a2351c38922470a95ac04d27a11a2e0aa868a94f74ad41b242ed85da29eaac4c2ef2b2155fe1e185c4aad354dc1ff556787ae559a430c86103414ab61cb92aca35f01e48d781deaa6f29641b2537d8ea21614a9b413182624df2a9fc39b28f954c6247812d0979508e3bc874f28c9445601e91152b3544463609110a8230e6c1b28a59284d4fe61cd9426a79b11f426b53c780c20e8c9c68357008a01d404b8035036e3efa39cc7390eb14ed6094815311660c840b253b38c8a14c27dfc045012e04a403980bf051e3efc0e953a7808a4b92581cb030bd14e962809186a6a30e8c9c65329809654c2856c03d215a4b9a98dc4f5080144563cd9114a5a352349689464a5af0d4444c51f187424b5288cc21b042e00ec0bc4e29a22a1e6c3a89119000201e47145119a22a1e6c3ae887907c63b4288ac21904364f32888c48f026612fa884c12b0552054c08250ff82aa12540958106a1e711f4a4350b1872e43d2534ca69221140b602b93c69e9307e48ef4a699e921d2c4008a6907320e6c87f90f325824f24888952122293d267a48a6907260e641cd90ff21e60184960911125ce40b42209429216254fc9d2511780c201ca7e3c54307f129a67e38a6920f32004a574a698e9629a487994d71e9129a653492c1222129a653494af1f8d29a63a587ff0eaa29a488c8fc707c23d240fc927494d31d2c7a4907921e61ffca1490b10eaa))) (q (ReplayFast.packedGroup 6 0x4a403d8e831d42398cb9c87489cbb509c40095d70f2e38d600291be9c6739bc01d8e31ad7238da712c045017d380621e80c2991b0fd493949c18d8259e24dec00b2379186e46c861b006e011c4de8e55138131d6096973a93a716241eb942a9383380430c860d04ca09641cd89c1074614dc0e9851b1919270663a8e00937b38cc6fb886fae8650a230dc9d30c3621bc132825903a62704719937f1bed226613e956e90df37dc01e839b10de01d497994031c7121be1cd803d0446087c03c95d70ea21d243a6879b234e1f7c1b2850f034e078471a8e31022e21ba30dc26504c6087c112861b017e5a24087841703fe226472e839b137922661a8839b1131186e46c89d304ca0964712861b12a238040b581d313824fd272ac0791bfb1d2c4008bd293830e4c88b95fa8c370f8c30682230c36087c0f09755034e112c28789c1073639524e0c26504c607fc6fe8e5d1c3e07cc97984211381395601e95689c8f1f7c40194ea9c4b0e6c7128e5d007a391ca018e549cbb55847074e4783e6391cac1874b20f1391ea128e869c4b0e6c132826303fe26f60f992f3074626f263aca5926fe383a4e9ce2511b23aac723895187c607cc93a94ea91b3274c46c8c751cb923664a889d303e6012446c8edd1c4a4b9c3a48755235a52649798061074201d47368f3f1d7d23664a889d303e6012446c8e25293200e49ad48d984ca098c9798e2500ea07fc73681f312f204440f3813911b131d602493e493a725440248c752eae0f54132826303fe07cca128e7123e24bcc4bc85af13a54e1e08780be98eb0e941ea92d502ea099412c81d3270e072c63a83992e5a383a63acc8f0b5e31d2b96c061247125460248e4707aa37dcbab8e33007650a40e589510ea20e4c3c8972d25a95d5e99d80712ead2546132825902ea00ec0e581d3280638e497983a112a15d5e111821f0a5a0692baac221043e1b0409c8306aea71e7c1064795a37e07d43ca820ca1e713bc879527590021ffc3a5875524e95d46a1880012d715d3e0f08300ae9b15542f9547d807a43d403c810f28f95d2e1ef94eaae9307ccaf55747a3464beaba2ca072369351616582c11a8951b61d884b09dc32004a3687fe9d7f3afca858ee0ae871d343ef839b2c355d061eb90eaae7f1b9439753e5843e08949f252f3844608941ab92f297cf10f4b9e4bcf97ce0b145e7573d808a5a22b9dc48f2a194df601e807d26fa1d240079739a34e5502b71c00d291d585604b82ad2c29141e2838552ad4b191430e53b7adc65a9400093b710715cde8f191db0a76068ab9ac52d07aa2acab99c04f07a60dc2b98c4570895574635a83d7282f5744a0b85bea66b0ae418248498af20f9c2e8884710921e5c3f4933527955cbe00293caae5b143c0be518186aa01248c0572b822e54ee01d807ca7371614a9d939a8ae30e642b8572992fe05dc4cd57278c261b12b92c03b007240420bfc11d045a05fc03e570b90764e8aad1c39b072e43027e3c39b072e451a683c0432b451e3e28d8fc68ecb1d943c74d0387c20f7c7bc4c799a0631e42b18d06a0e304448385709ae12047cb8552238c16488ab91c65908e528ae515811702464022aaac10d020e04ac15946ad8d5a5552b90cbe318121c04605571f85962eb25d0d47100f12dce5d18b73099a2e82b8ed0ad1cb15c6e09a823f05fd10de21b809901815c666da8db10ac6323a0efc53b10c103de09a86c12d3d03ce07980f7001e0ec40ef5717ae2e045c09190a0ae2f41d408c910cab7704dcadd571585ee0312b64c1a1257e5b22b89c15305525a8aa68c43d29a151261ee9448ae231ad4ae8570f805e041ab86d3c922b95c2e08e910cae1340ac0919052ae0f04644a5570580c20e8c03991b908f121be14f83a8875721bc08343a987520eac94a51eb891247aa411c03d0246208cb81c69124c15c0671c8e3b0c395bfe35a872eadfb0f2c25f56fb87c23fdab59c5852d655be604b96f7825202fab7ad3c922a55bce11f96f1874e4ca2ae1d5c306c95bbe36083d70b8d5bb608c9098a6a301849a856eb864e17bab44c2252d115ace01e96b2aa8f087caa356e990ee1b629f3c23b27cd57ee1cd95faadcf048c08b9094adcb126c1e856e38af2243ab70d3b102464caab6fc74319b234443828d0c9037206c93051a1a3421672b6ed1a12c415b6e1f687b8adb31d0c0d256d7a39e12c2b6ac061071d5b4e30986c2ac5b58b41b256d1882e1a1cb3c56cf8caa17aab66c47d09555b2e7d081111f1957c6af89426ad930b8c085401d805e007406356c787c652bc404808aad8b04740919056ad870ec42555653826e10f4b29969ead831474b1691ccad7f025cb3056bd8f2e076aaddc48f2a6604dc0258075091e3a3c04b95baad77194c32a8730ad730f8caeb51a1807a4682aa8c3f30e661cbc33186e727120e2caa891e8ad6f00f41f194acad6b11b439956b387de07f4468c8d100f15ac69a9810ca43701e43a887490f361d5490d5469a8d20ffab57c6f902c95ab614f81172afa4caa3a3c43b0e8d224601e84b7097a105c08788908b9f193432785ceabcf08fcaf356ab822201dab54c3e12bad5a9e14f957ca9a304eca6856a58af24752acfc03d0a2a567a970d2e121355a8e09695e4ad430d24095816483530c340d4569f887a12eab4ec32105ba20c2b4dc1370975) (q (ReplayFast.packedGroup 6 0x1ca264fcc9f2542005a64fc6910d1e44ca60ac3550a612fbe5f797190ac215b464f4beb983230545c84b8b971615842b68b8e97172e2c2b18bea9bd72f442b08bd89bcb1054342861c9b630d542d58530994719541939546982f0d5c2aa4befae3237ac2b28ca297272fbc5c98565182d212e425969f1b6132868c58af2946f328451b8eff02363c2a51bc113146d328608e8a2a993b04748194c99993215742b585671941326664c85610aca327264ccc990ada37926f1cdad1bc615846f3569f8ace37aab4ccbab0ab62e9ab3acc170abe2e4a8c5c56912d52b6656c918b1bcd326e25484a714f9323e64d9675193e157464756758abe15ac6d84c9b993636b42b28de2acdb17142984bff8d2a2eb25fcc32105652e0e5c18bff17f2134c6054bff899e13345ff4b8396fa2dec2658b82973f2e8c5d684a3173d55be0ce95ae837706ecab7561983725d72b06c39910c6501ca7a547b9406139267ac39728f5266602b839919ea2662ae7c3e3145e1002acac18f155d55be0db8034aa2319ec378549d87ae122435a9409097a105c08792d6a933110423c53b186a24ec20c0c6e9065e13aa0bdc181000a05eaa24cd5d057a365a285c03302e6185c308850b2dc92b6656c8c9b0ab6327a56cc5690ac6378a224c14503e611220bec17d0f2646d2404d3d9101251222d0c6a90b421aec56c51eb887a47aa9f2c15702b2585a9d0c58907ea4d8a9b0c3d514394a9e3a18478a3fb380421e81372c3210dc23293d499eb501ca574cf1ae16545a657d6752a7530ce21d93a08893112495381d895972b2c66e82cf195d2b2e16682c9197d2abe147958e8d4306e4bac469d8d3a17f4350499d8522267254bc21f051e09d249ec18f26cd24a638d8330921709e4485943c924b24945658a9709a624a2492c925155e133449e4c2b985633c461684d31a0130ae67a8c2b099630ca67ac4cd099e33d26fad36123fa37d46d053bf87a652629dbc0490742445a9b0c6cf2eb54bbe3829756a5970f5cb7b525f872e4eda929c3532b9d443621e9698a2170c34aca50fb86a64d82049c47d0125020e1f780828a1b149428650f9852a4f9211ac633046943c601e9724a0eb0564b36502b826e5a7a7e2c05d2c193b3630d8ecc87070fd41c14f458086497a151c21905453a4eb1395109d230f2c9df4a3f8cf60f4200bc0170101282e3ab874b285127960488115293910e61018d20802f005c88684391e8613bc1ef90fb1e8a279483a93c72a4640aa4f2d0f921e210e400b910d1e863d147e2910b07be21560a28ee12a4110e67a290fb21f243c421c902b073e11044f24439802e443421c90fb21f243c47498e9125ce1d243aa839f10aa4bbc0288fc507c6021c09f92cb0772124c1b7956f06e110e687d90f9147e43c200bd0fb21f243c421c80171e8510e621c92531f8910e67a2874921f243c41e990fb256a10e4505902b283600dcb559074a4a73d1487c90f107a643ec8d392b5087240aca0d936b20e943ee7a2925321f65c5e1cc9501aa0201ea929d0f921e2442e9609717021e494cb84804d08824b9287ccf45073600f4b5c8fc4a1df13347a140c980ae1b941fa85ef0bd207b429e80c8a0e705147dd4fc3800200144f14f43aed643bc1d280811f863d0c3a588012ed643bc43190f900c21d443d3804900e640a60e395449e875db4885976b21de3d0c9739029088201ec08c93a720e55db6bb592c121dd5dae7e1808112a23d0abb4c39b01015846b088806aecf1b9c397576587c658f61cd963d29d514360b885490a193aae2c28eaaaec72c0c0ff576183ea483a2cdd2d50092143c1b7859b082e51b2aa1c1f9241d52b61e185bea8630cdc90b53cf87de4f3a8f0c5df23c1372e1f194ad000250c26e4cdc91b1a1c046e554878842521a8e9c11f23a64b9a3f5d5430fd6150c2bc83e70ba158c6b1881a28663178c19886f2aebf0e5c9a7575ba3fa37d4bad575d865e081a6fac7051be95d6e37e8d9e9beb1c2c6fa5759865e56a2babc6fd0e06365abaac2932cad5d0e3f888648fcb00f43f28366ae77145c79557398a2a146c79a572d864249728d2c145261246949ec561589325852b7bc6b50979591e030850123d1140e02492d506de190c2818532ab070fd42f985ed0dca17eaab7c5012629486e0f9921aaa9756ac2df531780ea4c5a755c03d06a212047555499888e47aa755c7b90e923aaaa3fc09129154a6e2bc929aa82b122498586e508ae552cb23401790aa005c50553e18922124c1e583f50dca17d4a6085c30bd21abc9f053f58d6e5302284c1bf0a1215529f2c72715e908d613e80ad04694e4608b811d1f054d6e60e8c190e06301294ac04b047e069a78bcf411e06045478b450d8b1614328dfc46d28fd46f6023939100e53b7602381a3051e585c95d96289d7f0f5c35a94c09d57046403b4ea5822e01f23cec41101ae02823bec77d0f3a4a52736c03b2d71394e1dd83b9064e0c8434244ed882e13b2718c74b00f2001ca0a4e01826e380207ac77501e92366022821f044a5bda30dc8d90c3638c47298e6f04ca098c13380471c6e07fc0f983991d2e4bcc9e480751d4a056c48a8e629ca7381c71b8e3383e6483a718c61b11b2381c30d88d91c6600e47184e339ca638cc7368e309d0f087c738c225017d39b610f8225000635ec0878135026e) (ReplayFast.packedGroup 6 0xe8c0b2813f1f3a4f3c84283f32aa246fca9c909f8bb61cb283cd2c1210e01e43a5880110c641ec9e4908120cf0f7c84f47c79f46044408e87c720ce4b048355067821e04740888fa30f8e0f5c01c86c12b424b0484083df20ce41e484294c1210e427e2798ba0a0f34b0436083d700f21d2c400942710c60e4c83d84bd2d120f04b2395c0a0cf04440f09061241e07cc7ce47c78f8e419a717c4171c5d419e01c839b20ce39447a15067a5a241e47cd4fa38222047c84a97150072427c83f8fa321424cec1ea938520cd530e28789709f475dec7d1509f823e0444bd8908b212a0e6c0518a2b2e2a00e49e4909f07be0ffc40087dd2c365234a619067014e42840f08b34af63047c08890950072528ab8ac0390746422c1c994028f1f072c3c756899cc6399435fd39f0d7e10bc3564de183e6477a1c4c6590cae0e226efc4f3210d36666ef8de10e163662968c7dd0e960f5c24492d0a6ab0a5c23b45a58b4a16dc1e84d179a2e337437e8cda9a2f1c143808d129a2b345c66f870b1a2912feb4492a907ae10dc9aa84bea7bf5c5406053a1a7be4e82bd7c28d05260692bd6c1e125295eae1cb93f0af530e5c9bf57a78d461abc56a57a58d561af456a57a38c82092a3c4c31713d205343c487c4af430c3c91f579f8da64b0c2ea83b10a7a135422696d4af3b1224ac547a38fc21f7c8e788030f4612aa487c39b121d4c1e0009306900b13bc23e8804af3711f4988547d89de548a712c6b526b23894a3e57998e3a1bca610c66b054d302e0568b1c81eb03d43ab4c07981630843838c0698171c143878c0aaf2f011c039454f87d2553a032c0650a9e47a21fdd28b07f54e6e0fa939aaf2b0e6c94648498a8607d44244a2f945e5482bc9c49f2c754d062879340a82711f497f868d09e2504c41f5791813235ea201c4f508055d16ba288009c6b38d403c578f8d561872939c3f50bea49ca606c4a30dfe3032abdc28b0c4255eabc6c2850c4a5e2ea1b895513b15e2614a8af4af0f0c9c94e52bd894e4af4a1f57858c5a0b2c1184861852218ec4309366af0708d44aa842cae5f01240dd92388c03124c27245fd8bfa1804214571185f62a7ab71c0cf01d1094e269831f04a6560440c887cac4f0a0c3b487d18fa24664070556d8c7655b207ec0fd056152f631d82910499037606e94bc81cf033c0735425881a02dc07f80a0a70f18ac11987b10e8a204443a84290c021a6a8d1d51114321712722c3e1263538de1f183e11df538be28789449c4b105c28797109c4715e41f787fc9a5b105c55b47fb8dca49b2336c1631b3d165e2bc85971072210c3aa8753238e000403c45cf83f20fbc9fd44d18dfa1bfc696408387c215e441c87fb0b9e210c3d4875503f2020c8e3808b041e556c18996e309a255c433695129c1f011cb134e07867a083a6fbc21f044a3892507c221043e0d241814223a36a283c43c41db9bee076c71f82231c72381c1ef93c91c89381e1118e3900c2186cb398e370092487c8f8850f236a210c3a993ff25ee38ba111c21f044a59c41ee839910c638dcaeb8801009200e43a58e2f270e01ea0edcdf703e6076c7038eb500ae0fa444093fb0eae088c3a587971d9a5cbc03c4e079bee076c132826303fe381a0edc1f30c360f8c2bf921b000a00040ed91a329a9381e03081f30442483c73a804725e6487c03a8979136e399c14f808103c23b34bc1850f0a2a47c474d4df79c2e37dc30d83e303e650947078a2f29d6381c9e492c11c46548470f5783a36a20e4421875523ae1d4c7e1cfc300f157feaff8750af0307cc8da95e9041939461ef95d68447164c30d8223043e071c0e58e75008e39440cf577f8ac22b5abbec48125b11dbe1f193fa89af0f7c27984010ede135abbdc3e324355de60f98e3e907720ec200574783e65d1c44056518ea2251457284172ca216726e6c4e30666036c37a861308c90c6e18d80cd12e9370ebba8dcd0952370abbbc5ed0de55dd66ec97738dfa376abb8c35506b614da4a2c03d12895dbe1ac8355076e12f42255071980a41c460c576d8d0a2b52bb5c355076e171429c575d864e1bd2badcbf7180a128c60d57598cfa472240bcf191e9e0454782478581a213340a687870f0a205c3e084530c020a9a78bc0471e2d37968998517216d37366ee84a51b9936fe1e083c31bc934a61f196229a4f349c69784a51a51349e25484a71a4d2fd66df8bf4973f2e7cbad975919fd5d6e25484a719d55d662528ceeaeaf0f341e380349e2f073c78b56758f3a0284206846eab7f56fc08c81151e2556fe7ba811120ad52de1de83cf0b8d498e1db83c90b8d304ead896fd2b7e13aa608c40d08952fd66098bf509463002606c669099e0c7ca5b42a7862e0a9a5c7c4cf063e5602474d26309f1239e47388e900692e365c6967518212e366068b8d0ab62e3a606c5630ad23032aa4c3bf2a91378e38486ff18412e4e2b58b9097172e2c5c94dd39486371e4258de29b7f36fc25284a71b8d36fe6df84a91ba55c960b8861ca20f4bb40059106ae3313bcae7570b89e6573ab7ec3b5077213aab7bcf211e855b965348f4309e60202611c703184530266038c090dfa302a838c70918353c5e0b781a2946f0edc1e384b8945728dc78b8a2b023e41c278bca371e2d5aae08f9020a3170eecb7e425389a6094a77fc6530caa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6e03681c901da0c9c38f97b300de0aec16d82f105e605840778109019a1b2434d87a92c921bcc26186670f111ea62f185d90bc20f444e381f31f051b2638f83272f6601bc15d82f105e601b40b082db0212072436480cd01da15340528d5d13de19ac61087890f8a130c3c0975d2c92049c30986070cf6178422593631e461c463468f268d931a6c25e41c9864e1c7cbd9806f05760bcc0b08b2b188631bc13e80a51646565a042c3270e3e5ecc03782bb05b60bc4179806d02c204243678337082e12ec0e48b2b188631bc053827d0c6619ac25495970e8a21d434f80851f1d072610c80ed03922d0c5b680af095240220e4c0a72012403472784a91aba1c4413e8633110a08cc3d487ab0426314410740ef82120c9c38f83370062007c1db80bf097a1b24b2486f30c0e199cbb780ef116224ac4798ac914fa029c0768c9b201103be26183b7097a007c01880bf069e042444f881503da072425288cf1276223c48c862d014e09f4acb905520121ec43a280ef041e20bc43a879f09ee523c34f48cf894a4924076889d014e40220e4c923115603b40e44815876e12f400f8031017e042446788151245227e445927111c22424476827d286e02b44aa95968d930edc25e801f006202fc08482190bb6178c364889f119e23ec445927111c2237432781b3062e033413e91b1286d233e25288cf12cb02bc053889c919f40247c780ed03e6245a44fc6c9003e00c405f889f1276233c44789230cd65dbcabd8639126d227e00f8031017e205447d88ed2ede18e432189050ab623da40ac3b7097a007c01880bf01da205444f88c7134e226a44fc0a5140a27b4335976f2af618e45004815a0123e0c25381f313bd1b2610c88b1157224ac4f888f315922724066864f03660c5c13e80a52366565a34dc5b50bf501b60b0806f05e60bc416d82bb064e1c7cbd9869b00da1b246a38c5517ba360413e80cd014a2594acb46d78c9e320a364c06d064e1c7c03782f305e20b6c15d97b30d922c5430f86070c7218dc37a833109862ccc06686d7177a352469f8d411a76129c05388151a7a11ac2ae8d388daf033403782db0576227c03782f105b61b5a44fc27d042e193c6b98d1913b206ccbdb46d78576157c2ae889f00e21b5a599c6390c3e30ec5bc8c4f04fa02944ec8b238f6248940714b158e3e5e2236bc27d17a21b5c6b6489f84fa2e2464286d7814a259436b46c98e3e0c9cbc4861f0c0e18e437985db1a86314c6ba827d2f1501b634d83270e3e01bc16d8b5300da2d442ed97990c0e5e22036c71f00de0b6c193869b16a62d3cbd98b3f16460bc458a82f316aa18b425386c9169201b4261975d0c0e46e42b28b3280db01bc16d83270e3e5ecc59f8b230d362d4c1788b1505e62d543168295169e129c364865511d22d245aa8b15169e129c44f88a1167e076c25d80c3169602bc828847128aa117c3ce82750aca2ccc03681ba91d318e487c46c988d611b45a68b4b01a2133405788148d370c9c38f806f05e60bc416d97b30d361bd419886f30986176c3648b510ac22d2403897588d930aec1458bd500e237ac36480cd18a6158462646c985161b246a48d3f0c421c2425388e90cb92f565ec8bd50c4e085c32580a504661eac62b8c87184a31f4641c1b30635315e31380a504661eac10b864b0ac6314c68d8c51835a0c6a34dc06f05b60c9c38f97b30d3609fc1458b3e97b3320c2b18d4297ab3a345ec469b80de0aec16d82f105e60c9c38f97b30d3634fc5ea8c512f6a2d3a34dc2bb0d362ef45ef8b1516f21c24a828865244a1f5a34dc66718ae2cfc5aa86270e12129c34d887324765412bdbc31b0f55315eabd8c571a925ed606686c98c4e1b22bacc563166555ee38484a72af53a362b18b88839303343c4406f864e1c7c82f97b303920d34037816304be3ffc2fc86730cf619f430386130bc25ed437583d1259a00c400f8465017e5dbc23946498ad22b3a037c3270e3e5ecc82f81630392058437997b50bb2176c37a834d04ba097c7ff865503b6079c2d7806f15aa2b84bac964103c501be37a91950de65ed42d985af0bb6076c0f1864924b2515432a97b709b611dc03781a5005e3a34bdcca2b17195ede1fa84e708ce46f2bdac5b503cd5ece14682eb069907062f481c10bdd5ec61ea852d0b8535be6c28db7058235bab8ac3d506dd593e284855506b600d283cc68d09ea41e2981c33d2c9d486e0f9921b0afe00140009302ada30b145cb4d17a65e3f32485c0ad1215345668b8d1493ef11c44fb8476acab1964b2a564789ea20ec97f5579aaf25482a97c6b7047e0784a97547187264a3200ec23f003a5eb29c2c03b25a30f8c5d050799c922e827d2c57f1cf939566eb8dd90e16364a2a6cfa3022200e408e87c701024b0483e854d213201e428a87510e9a2b943ef859d2da20d9a2a6c7c70222043c7d1811d01024b0483e8e6b1cce0f5c36084bd0d7e59e41e084170a9a152473190888a930e8c2a495388a9b1b04b3c841707ae12f41e583c11cd6399c35f92c120fa398c8448061074654e48df854d264216fc2fc951f1caa1cb2731c39726b13956965848d2b420d24b5747c79cc65e5408887c71cc600e472a8fa49ccb51c4a144e639f46044401c811d021e41e4960906b00f2534c35c83490e921d2c3aa880110c641ec0308e631cca) (q (ReplayFast.packedGroup 6 0x584a12bc621247e197412a894c849301d402e96288433029416482330f6248a491287d083f70334188897481cf1014073880f0855072631087090cb906ee13e80a50c5a0b3c12441b58e465e22072d4a50461038631b8daf0c76355431c8da30c6a36f4303865f16be06d46c480e505760b141678d7117e60c8415a925d18c2324407081772f0506d631d8d5516be09f431c8da3015a18d46de82cb1b56128c386938681cb18ec6aa86371b5e36f43158b5f015a09f411987b10e8a204443a8dab094603ac2fe85150d3d03860668b5e817b33a40e481bb192236245af8dbb036a355405e8865244a03946928db903f6033463082191ae20b040708dbc843317c40788dbd059a2fca0fdc28501d103862d982bb03d6066c07041c99b5636246dd81b51aaa02f44338a870e1e0a141a0830f061a34946b88ce905be17c43968a68837706d46aa81bb031e33a20ddc1b51aaa0a3c6d58d8916be36ec05e8867150e2194912870f050a072415d92190c8e11e205ecd891b561c3c1428a7714ea538c6d1865d0c4636bc0fd8c912aea0a3c0ca80b9017a06ec0e941fb850a19743118daf0ac636e46d991e1041634920dacdbb1b1236ac5af81b50e1e0a14a82886510ce489454381c9a33203a20dac70f05760b2416582bd19d22fcc6de8d710cf2541442f92291b7216cc0f5817516be08d46d181b1896a47fa0a6c0cf2f05049617c959481e30b9407e40ef831e091a072c20b19d23624175828d27a603862b48dae81a318dc87c40a9874a48e203fd4c700f501b6ac381250f021f1200ac3270e3e0584042978709b619f437985db002a076c32a806f068e0cc417897b3008a02fc95d8fc5005e09d40e28071140500560ed8655064e01bc1a3808507821c7cbc384db0cfa1bcc2ed867b02c20cc426182f105e60ee492c849500da0aecbd9801500fe02a40688b2b16622cb459484a70ce256fc3848b2f01c2411c81e8f0b06f259c459283a5206503862a680af1eb62c9c1bc846d16490346076867101a22d842538b6481a303b418b80d1039219ac3c28b6c81532d0459080d103f501fe03f80a901c2153405380e501da19c479384f51e3903966228c41189630fc33584a72af63d6c624837908da30f2070c0e101da30d40778c4a81c319c480684f5200d02a66218d5d01da033418d407f8432029413e807f01520c540708c6318de31a432880cf024e06cc8d940e1814a515c0778c648153515c61b407f84fa029418b80ed019a0534a1a80e0802b0c9c38f80850cfa1bcc2ed83312f0e130c26d816100da086403782f305e20aecbd9869b002a2ec45888b751776236c5db8bb304fa033418b866b0f12515c3eb80f101521d9c3c1920b12ea053c8f681b1036a1ce48d64015864e1c7c042867d0de6176cbc384c309b60584036806f05e25ecc00a8b7f178e2c6c13e80e50dad0056036831500de0bc438f80852f0e136c193867d0de6176c34d84c302c2086417982bb2f6606cc36484e116322c7c5898889162e18b4068827b12ea1cf43db82570f561f043c388192b2e08c40a7866f02d600fc03f958701e2587c00a427b864e1c7c03782f12f662c4c042978709b609ec3888b0c89c30ecc2708287170e1c4603889f68daf1d9c3eb43b3819a09f41d946c996f62c2c5bb80cf11311a6e327865117f519ee9c483908bb318e4bc44085a4420212077c4a7138902160a58085064e1c7cbd9806f05760b6c17882f300da058407781092a3e17ec2ed85e10b5e16d425e8ae1005200640f780bf0bb21a6c0768671094e1b2457489dd036619ea364c4f109de427234dc93512722234335957a8cf703b433884a715fe1ed446245d9864e5e2430386390dea23ac273846b0bb203b4338d0090a9a3c7a2ecc91f0aba24c20fdcb2103f62d1a18dc66b0f1107ee33581c981da1e220a5c3270e3e5ecc03782bb05b60bc4179806d02c203bc19b814b0bb6178c2ec81c90c0e1bd418d8671110e07ea338c27d0bb2178c2ed82192b0616d45709573119a23e4270c0cd07671b5c3b380e8863717642f185db11be07ee57085b52b050726193871f2f6601bc15d82db05e20bcc036816101de052c2fd85db0e3e16bc2da8ae12f1207bc47c855b1205052e38f85f881cb033418a82190f061b5c0a78bfb03f6194418d4085864e1c7cbd9806f05e201b40b08219010a2c645be8bc32442033413e8bb501d21d9c36b8c030bb617e2042c06f02c20c9c38f82f305765ecc04280a301ca2cac6218c6f1646049a072c3270e3e5ecc03782f1010a030c20b80a300da0bcc15d831701da07245b68d5d158e0334072877f0f0e1f0c092814b029a0a9c1f6847d0ce20eca072c27d12da03920e4c06d01da0c9c38f97b300de0bc404280c301460aec61087c30f8a1ebc3c08125093a07245a1959704fe23a45b541c98f5e01b433583270e3e5ecc03782f10186028c15d82db05e6058407780cd0f12130cb24812713de2b842da844107b1049e13e9596810b01b403782f305760c9c38f97b3010a0724093869b1aae371413e80a50c5a3084acc8232824f01b40e480ed064e1c7cbd9806f05760b6c17882f302c203bc0848b6d0cd630843e2878109c216d4093854d201a0494346900a824f049c38886c889c322bc38f832715c250e4b24867b09860f443c484e101a22d82364c5b51e45) (ReplayFast.packedGroup 6 0x227c59fcae715d61c2455c489f86b60d5c44f8550962f0d6c1ab8acf1486258a44fc35b06ae290c2ed896f12e61bf44bb48358cc21f1c1e483b706b600cc00f83570e8620d42a88a430aaa517c2ed88bb034a097413489ff15ea171c30f8639162e2c941a6967905760b6c178889f140a2a445a488c6913f007c01880c7078e042c59f81610dfe227c49f8a95141249245164b3f93e222c45a48a7c964b294c52b86ff14792c5e3e38b17164a082c4ef4b258f8e2c6e386870115992c5e4b9870112ed2c4e1aa90a903962d0241ac66101ce20d42d9899e906b039c3e38aeb106a2bbc37f8ab8906b039c575866107920edc41a8a4501a200542e348358f8e1c3455c46618f8e2c5c073835b06ae2b8c2aa826504ba09a4588883514960d34bd28a7481cf039c3308b13164a039c3308b13162a14f45698af314960a4c58d87c707920edc1aa83bf0b8a2be40c986fd2b56074c57e826903725dda58bc3c9077e527c58b4b1b8b72269258acb1515e52c4e58882951495198607387c7167e194c3a18b0d16222c6c3308b13168e2b4c2dc8b4d95f22d2e3868abe968f157c4b54b3f81ce20d2592c55b15e520d641a8af296370a5c58848358f8e1c3c55f47458caa19cc56a40e7964a2cfc073926323ce2c6a290ca4f0ab62902073cb250f8e16cc5a38b3f164a2c6c5a685b3164a1f1c07384ff95b61c3455a40e7967e46e430f8b4d01ce063c2d98175164a164c2ae84ff0a4220d43a28071169627ac5a7c2792f092d3629e8b3f01ce07842fc8b4f031e05d45928a4f148213fc5a64b4faeaa417caa44b4d8b260f241df91b90c3e18e429088350e8a2d347ff97550be52d364f38a35046a22925a5cadb0aba29ca5a3c55b156a1c2456d40e7967e2c940738b1b80e21bce379977f14c51bce2ae8b1a81cf2cfc59283c9076e4b4c2e391b90c72187c3a1801f006201c45a38b4b13ea1bcc07388b4969715744f588a91693007c01886f301cd2d1e52d855d1501039e1aa835704fa02b481790311f12039cb064a9d93ea2a0445a8a9d04fa2cc259fcb250066007c59f85b3168e157c2b1856515ae298c3a1846d034a157c5408adb078e0edc1aa8ab5096e072c25190b6968f00cc00f89630aba156c4a9896f08da1d0c0d28b4392922d064ab8973078e0edc1aa801f006212dc4af86f31126128c0569032967f2c944cd855f12852c962d7853d164a2c8457f4b33815a4042598c0ad01cd2cbe2b1856514dd2cb625188f29657417c0b1830696532c0458286ff15852c9e585898a964b52c42d585af0f8e2c8e4d689a90e12265a578caf112e52c861ad83550066007c2e48b1f8c6e14da58dc55b14dd2c5e1ab835b0aa20d5474c8eb10a862b8a58ac56312d52c4e1db835b06aa0d64ada853726f12c461e483b713fe2bd431b85be961b09643068af495d32ba45754b0b935215844cf4aff9352267c2b1894295e3253c385896e95d32b9c3858a44958f2bac580856312e52a4e57c8af30e16292a53acabf15f21c245794a6793e21c1c5044a03823241aa4f7c3e924352776521894e8ab306f42ac49d9873644924e3d3ab146927164c382c11359225e4c382bd12fd202632b826d04e2195491947c78f8e3bf43e383571eda55847b147c7938e276499987c682f3003c0bc47c7938e276499787c71dae3b641db835b1012020444b904f023e1afc8b348978f8e20240408ed71db2007c01896612716459c56a81192c2a4272404c7c7003e00c4091811d22ce598482747c793b2271c4e283c7076e007c01889dd13de043c20b80c10f8e29a425c96c48f8f00c44e289c713b22774087801f13de105c06087c71cbe39841db835b1012403435f95be901327141e383b70062041c87f813f20b62024a0d84ef10e91f1e08783c700621f1c08e80af014e042c534889d05be225a4f7c39507d200f4a3449dd87d24ac24ecc9c706ae452c1f194ef1389271e4e2803d06ae3faca518fe0938b0d547ea8355225e3d5c1ab9125134f07cc93a886292eb1084a5449558c7a14c24a6c54311f5115601e845500f106660c4819900692256067828b112924e69e48f5a926b3c7478481151ec924c65e782bd05962f7a48fcb972e3e2e6a281c3bb0a05240e08e953a91f301d4247974091d7182cb9348e989f2237ea2c80e291bb04ac0aa945491b7223485343678eae1f741b348cf896e02ec25e48cd809608fc0f081352de12316a5885c8897f10f409b84be915f1b8424995350c02117c2358899ac2e5252447d3e327192236112809f2a49222612e824b2a59221e0a895ee87fb0f7c1fe4885a09e13c48244875a0ae13cc82848199f462a4c8194815838224442f447a98cae1ea2408d475080d203e3e08ce48fa3124ca9247c5823a40e23e1d5250e8e470a3e0cc7b0aca342a3dac1f31fa511be329846e8f53194c5f747899a1a34443818cfa8f0f36746c987031b411e1619e8cd88f0328ac5f5477f84d215545814739a7420f541b8453b8a764c840d246f3818a4f7c9b346d79902244463f46cb83de299c2b38af08d9301840e185548d370fb423e92ec8cf7173c0fc800123b917f6503881d09ea1a34b6192f08be30f9c90944e18ce618d438a86c48857132c43b920b2b020954a5c431b896a4c32093c0ad024d020e041963a862f19e436543158c6e14c213dd5ed005e))) (q (ReplayFast.packedGroup 6 0x31c31f80ed01ce1f1c361867309c22ba65ee8a3c8c2b076c52542e78f8e0d6c1aa83590e1e1c14173863f0896138455f86550ce6076c3a342e78c2a0b9a549c13b021e0f1c01888e50216267687f8ac085cf04ec1aa881701ce1b3409d810f078e00c408582a905ce43fca1689b091cb0d5440b46158276043c51b44ff821e0f1c1db8355003e00c42708ac30caa19cc30a81db15aa18fc32084b9018e2a3450084a502ef02bc819413b81ce0d543e3817702760d6c298863d176d04ee27f813b0066007c0d388e501ce267417e81e6933b05dc5e345998cc21f1a27fc177133a239407680e70f8e2fac54984ff15e216643858b3f16c22ba441f855f15ad20fe1ad8355276516663e3817701ce23945b2899c89ff039c3e3817711ca26745f5813b031e2f544d641778276039c019801f02ee5b6418ac35b06aa0c520bbc7c702ee26740e38b1b169620fa0bbc599078e0edc9698bfa82771664472817709fe4d9c09d94bc89ff05dc4ce88e501ce1f1c27f870b16cb2d945f5c7c705f6190480084e089ff039c0f289a882ef05dc27f8bc78f8e2ede330899c89ff05dc4ce87c709fe1eae55f86158e1e2bca27fc7c7133a05dc2cc84e10caa13fc073835b06b2076c35686150e1e07ac4d44615958618542b4895e8c2b0d6c1ab8a430ab62ae2270c4e1159a1c1456144e18e1e1c1c5824177933a039c3e387ab0c6a05dc30a84e12372257c38389769637479c4b54a6795fa1c1c55f46158ca616641ad8359161a1ab20bbc7ab0c6a23942cc84ff0a1e267407387c706aa05dc30a8e6f0d8a0bf4b9441778c6a194c1ad835506b21ab456a84e10cf2299c0bb90a9057a286c3838a2c8f5713fc28787ab1636206458d8a7306b60d5c5218bc6963716641e383b708da12da3d5c4ff133a16643e383c7076e1eac5a58b1b096e157c2b58b6108da29923d5c99d0f8e1c342cc895f078e0edc5fd44ff933a166407387c7176e2fac3d584fe97d70d5429a8adb0e162b5a5dbc35b06aa2edcb408ab50e1e2b5a5dbc35b06b2194c3d58ab50e0e2b4c5db8ade97bb1c0c52b499d81da261c4ce80e703c92676472803317ba007c4ce963101da16641e383b717e6069c17e8beb149e2fee8dc8639096d2fce17b8986933b03b45ee8a41130e26745278beb031e15a44a74beb94820d6c019801f06ae06945218bea933b2fcc5ee8599078e0edc019801f096e18e44ce91b903492fce5ee80ed147a292c0768a410066007c5f98a4f23ce5b625f9c0ed0f8e1c0c52b8b6117d7156c5224bdd8b32039c1ad835512aa039c1aa83c7076e0d6c8fa84b68b33166407385fb01da292a2ccc7c70b321c3455f83550f8e039c2cc8bdd10d21a3468b8f4e97bf0de45714bdd86aa0d5c890868d22392f6628b899a97ab1c2c4d4459991ca16645ea80e70d9a0bf43e389a90e1e265a5eac59916ca1f1a29cc6450a7116662cc883e978f15745754bbb819e51823d5c35b06aa1eaa41fcaf901ce17ea3d5c6370a71166647280e70d9a18d4361867905fa2eec5e78bc713360bec17e897f05f60bf4019801f0c6a2f3c0d382bb06aa09e43188bd5134a260c96989432e5242dc118857f0f56166450a883f27a2473ca424bd586aa21a44d24bcf86b630525e3c63501ce1b0c33988e50d9a0bf44d84bbb8c6a039c36186cd05fa19cc3e387071361239607680e70f8e23945dd8bc7120a23cc38687071212243431a86730d852f1e07688e5178e1f1a5ddc0ed11ca1f1c5dd8905178f1c3c4794bbb81da23945da80e70f8e0d6c1ac865311e61c1c480890d176f076c35684e0976b0f1c1db84bc97671c0c5794bb1878e18e4bb74b97803e00c405f4b8986465baa5c3c01f004e01ca5bfc32303fd2dee066978296f32424482870911e52dde4d489430ad2266a5b0c35b06ae2d82076c0ed16ee039c0f34b7781ce17ec4d24b238f6a275a40cc97314e615ac56d414b99422b4a076c7c7078e0edc1aa801f0062058c0b0810701da0bac17980bf097a205c1e3890111e624240a586ff121903b659188d700620f1c083835501da205e40c88169647007c3e38031017e0bbc3a18b2281db0edc01883c7020e0d6c1aa84bd05ba244c4c180ed2d112ca65948b77159a1bf45644b778e061c245844b75819a06ea599c63f0895273600f8031018a0d544e689b51136270c0bb8b3296db0d6c1ab85df23192dae58d8b090e0e2b22330c66116cb2c043878ac896ab0f241db835b06aa17142df81e1163d2cfe582870116011ed60fa87b4913f186c74d48358e1228f2330c70b0e1a2b0a073c35b06ae039c3308835113e16cc4d48b3f16aa15a42b38b5f94ca290c4a94b558cc2227c073835b06ae2cfc2b48b5516be2d862ed855096bf01c44b34b5583b61f1c5a087050e06277455c8b5386b60d5c32b85552f4a2d4612e91ee96830d6c1ab8aef148625da4eec35b06ae27745224b3f8b56076c3e3835b06ae2b3c32b85510aaa176cbd2825d04d22b7c1a687051481227e41a866101ce1f1c1ad8357113e2cfc2a885db16822d442b48adb0dfa2b7a5a8cb290f8d2d262b5856d15ad2d061ab835b01ce198441a889f167e15442d785550bb6071c3e38d1506aa0d5c134825d04de0f1c1db835b06b20efc1a6816102c613ac25e846508e6190c22588cd0a6d2cfe59f87c6913f20d433080e70f8e) (q (ReplayFast.packedGroup 6 0x2ca657e85cd15c52b5e13882652f4d258e50097831185253e56b8563159d217e4a7897306aa25bc5e382850ab619744b1885f0a6a20fc914817512922ca41184c1793be2db45754c158986133c265893b17ba2ab2601c96f0ab6258a29cc19b0a712fee1e483b70b7e4f4c2e2427f8c4e09fa594cb2912e527d656d89f5059629025f9c3c9003e00b401383bf00620d5c0e0964f0bd114e61ad83550a71261e1ad8359043e5a924bfc987059625fa5f5c6530caa1caa3a0caf315c6156c56945ff86b6305a2acc35b06ae1562229c0cf0ece1dc4905886708a617fc5db427f84fe1d04a824ac395261bec5618a8d1402128c13c82cb270d2f761ac835701b611925eac3c7077e05542754bc786b60d5430f86210c5214c456b4bb7851619725c7c28b0506293a5b5ca930df628f451a84a3085620a427c4b65a2460e648964b5f8de62c5c532856715cd2aa62e6944e9143228451c8aa92216285a450d6e3114a228488588c2969b06cc1ac835701b6581c23241b383662a4c52940e79526039c5844b4b87920edc1ad8355163e18dc0c9966c967f13345584b2992920b2c4a74b1f86b60d5458f4b25962a2b8a0bfc03f02fd1666193859888571bfc2154b218736583a588c3a529312c362ae969e95e300f41b24ae98dfe2e3a2a4c3f30a912ad61638c20836b18d40da406587e60192549c687015d299e10f8edc945b5aecaa840c987d20322496c3eb125927c61dc95dc93930ee49f0499d80725a524a1c3a5262d238e1dd8e908f5f0f7495846db822e4df234fcc752b75120e1f5848285e30e6cb4242db8c861b6a0bbc35b06ae290a0a6d7291285049e0bb8a7c815f06ec3a181b3037602bc4f38a4b12ca290406388a5024e28d41af8a3108d628e428d814c824f2594520863908da46e4518856b129d02be0dd80e7078e0d641df8357015e09ac1318327064a0c842cc8343159a28b449f84eb0c7611945048ab1058a43ba057c1bb052a0d3400f8031015e267417897b3017e0bc40dd8bb105b6272415d80c70bf6164c0f089f114ce238447188ed0c5a19ac251869f10e61ebc093888a94cf129c1ab80ed207a4f0480b49f181ce005456649c9878e0edc3df499d82c626724d4c35506b218e4225499d81ce06ec4ce8743060d267601889b1133a0852057c9a503760a541a683c7076e0bc4bd984bd172e2ec414a80c72f122c4431b8901015e2b4c64d851520a5257e1e383b7003e00c406284b7027924a646b82c7130506ee3e381bb0e1206cc51e87c703761c245948a75002a265a428c16311e520662d78813832614d2326c321051a0b641a641bb81ce06cc5278b05064e06ecbd989a8842b0c9c10a41bb9186039c58283570376033406789371b9a2aa20ddc1b3149e28040b181bb1209039e3e386cf01ce2ca22ccc3c9078e09b4190976c885b25cc11ac56915b5039e3e380e715f21bfc55f40e781ce08d423688c708d62b243a18a91155a281426580cf015a09f44098850846b2594073881914e5039e4b287c70dfe2ad433487c70dfe1934063862901ce11b4458846b0e8629f454c823513e1039e3e386ff01ce10b42ec8a7c885b1f1c37f80c706be298211ac405042e146c28894bb0469039e36780e70f8d06ce3e3833703661b3c073433195220d7c56d41b38b320cc40d9896515f106ce3e38b4d06622c245b08aeb0c9e1d0c502821704f22064539846d1522257c8dc846b0c0e2ab44638929019e277c216830f036646c24afcadb0abe25ca40ccadb018e0e4c1af8a910c7246e440c43318f8e1c342cc89c916d62d3419886072372257a4e4c59914ce1f1c386835b06ae2dac4e48dcd061e2a643288a930e8646e452189f10c722ae410b827914fa06cc45880cf2a1d2a4e3e38b4d12be2daa533c5990f8e1c345b58b4d139224ac533895f92be2ad44b2c92312c9257e4af8b610abe2ae2533c30f0f8e1c341ad83570e8646e452189f10c722ae410b827914fa193c0d988b1288603348d94965a9622c82491c5af062923964cd835f131d1ab6497835f124513fe4b680e885cf0d6c1ab8b5e82ef0d7c55a413b86aa0d64323844a81db25944f680a5115502be54480af13f9031e3e380ed02ee031c073cb6b1649031e1738177018e194c09d810f01da1f1c1e3835b06aa0d64018863501ce13fc56a86ad0cf2042c254461594ce292a27fc1db14ce1852254c4a90a9a3cec0898f188953408480181171e09039e1db835502760f2408783bf018e18d407386c30d9a49dc40b82e785ce04ec0878b9682ef031c3a1813b021e007c01880bf01da239427f89e714a6031c09d810f01ce1f1c1ad835506b22ed464f8303243a18e451a84a902ed23960638635106b2c343a24661894a2b2227fc4ff0276043c173801f006202fc5da80e706aa1984434903513fa029445f466182760b341aa8a93254113fe09d810f05ce007c01880bf01da0edc1aa88c7140a0294164902106062b0487f925911c90b9e3a180c78f8e20d433088350276031c27f87c6818f20d457480c705cd2ba62cc883581da1f1c527883501da293c57886150e8a18f452085690ab62772063c13b021e007c0188ae9018d2bc63e380ed09c3138494f4835906a294a574c0ed0f8e087c320874515e22ba258dc57f283d2bc610f86410e8a1382063c0c7087a04ec087801f0062) (ReplayFast.packedGroup 6 0x49c08789df03660d5c0e495df28ca1d443c8898f0ca6197c1ad83592bf61874333801f004e01cc14b8177038e057437d814f163e568c0e981ab0372085c1d9827903f6193c57589f912660b2c45143b386220c3c48b41fb84f20a0c0fd893b125e246431485150596564a13cc8b5118e227419885150a3e09e4ac941fb85060334074911903f61d9a10bc8a513ce26ec522891d042e0eca0a7c13b13be06cc1ab81c92bbe263c329865f06b60d64afd861d003e009c0938073052e05dc0e3815d021e0f241e383bf2c2e22bc18586e308ca1a1452e82ab06523d0caa482f1029e26ec52285cd14ad053e198814f12760b2c48c4331918e0b2c44e414f8506033407487670f060ebc0a7413b931e194c4ef81b303920d5c32f835b06b257ec30e8667003e009c0938073052e057437d803104de037c0e9846902760cc435689b106291ab60e486ad138e228c518433192fe064c19889c713ea0b2c1af89ec827707244c7812702ba009c01880df08d2007c039829704de074c0ca818f11c9049e4ef898f0ca60f241e383b706b6007c1ac8027024e087c31d861d097a059403989a90d0a0cac50494bd0276585c06d84709413277c0d981c906ae263c09381650ca618ec1ad8359043e18741e483c713521a14195801f004e01cc1db84bd2bbe00c406084690c46282411f9617031e54ccbb488d70246045c1cb908a9413194c31d835b06b2087c30e829107920edc1df936703a649dc137815a9353277c0d9801f004e01cc4c7812707920edc38d8b4b0b7e26940c781e48c470f1c1df86e109c9049e4ef81b30df6263c32981c906b6007c1ac8027077e00c41ab80bf176a26a403982972bf6197c238861d02ca2f7426188af163e188c1988a31024e03b464d88e893bf263c00f803102c6277c3938349141202fc0b1898f17620f1c0188161020e0edc25e81c9170e2d2c515862294130d141a4816102c6263c14a8653003e009c018821f0c76486412580c108d2037cb0b8b8693bf0f1c018816302c2041c4c78a9301ce24ec3a18ac912120f1c1db84bd131e0d6c00f8359006202fc5028bb113be2a4490e92491451277e4c781c90c6a18dc19849b1931e2c7c0ba859306ae072437d83b702ee064c0ca8b4b29821c6c06882f101cb25fc0728b0915d6294c46385cd1146277cb0c893a81cb039434c8a0913f222742e688a3136a586448c46998c5a2d3ca52869881cb279c452862d04fa039434c497f92fe26b24c8c0272ada24f49c64953803e00c4396816312a5263e5c381c914ee29841ab835510320d6c5218b0a922726c44d689911226094c4c74aa984c616624dfc83f06aa00cc00f89be9387255c51a820b138529de0e4896b15e509ce1ad835904ce09cc3534a738c7a313a537c1f9007a4dc2531cabf15f91eae3d587310f8d29860e486f386b60d5c5a486f316be2c5c521856712dd297652e8acd167e24fa52eca5d1256132c4934a5d899e134c54c4a5b83f255e2520c47d2ccd28c652088aa942307241ab95fa93d70d6c1ac8c4c92d70d6c1ab856d0ac2261c4b549bf833e14d24c3ca4315c5254e05f88a908f124861a4873291530f1c45448e78caa0d544c3867f2b56066c4c148a98c865dba41ed3db107a578a43fc2f703cd188e476835f11ed0c7e31e874485cf076c18f41c994d6076c0e480f105ce0c7e38d8c3503650b9e0e48a6b01e211e45188a6114de1c3c3e3871714e60d6c1ac82e705960b044f58a110c8e4872173ca6114de28c438787c70e2e29ccbd09221137d03c60ed8a3114c20d6c1aa8a770e0e0c4c3e380f114de1cb414282e7115211e431f83410fa6595491d97a7176e188c2988a6285cf298453b80f103b60d6c019801f06b2009c01884790c7e595430e867914220af415f89eb184a239a078c7070f8e00cc00f802700621c8453982e705760b3416582c11316239c4f58a112ada02ec52d8c0d01e22482173c7070f8e1c8453982e710fe2a1ca1f828311510b9ea238ae90986132c4908bdd14b907260e482e714d6076c3a2863f0c6a11e2173c1c914c229dc53587250f8e1c0c0da8a6e839329cc54981c90e3a29bc31086fb05ce22a45db885d142a0f1c019801f004e00c40b081631242239c0838ab5231e2842173ca7306922a4a0e4ca7315260b9c4a981c9063e29920e4caa914e62a4c5978a7714c229742658a730cd22a4c37d8a6f0e520a245b681c9137e217418e96e8955329cc53b866915261bec5308aa914ca2cbc537872905122db40e489bf10ba0c7443b86d915d2130c5ee8920965f1c9c6104aa994e62a4c18fcb2f0e4e29aa173ca7314ee19a454986fb14c2071c1498a6b03b61c9c1738a6f0c420c7c629885d10ee2aa457489bf0d42248218fca6f0c422a4c37d8a5d09960c7c43d923b18a72edc454431f8cd22a4c37d8aa9063e541c4df89210b965862628c1930b890c7e18f84d32b012906454835f116914865278521148215a44ee4c4f86b636c2626c21f0c821872625c6532e4531263398635263d31165468a850ab62a02312d5050cba18944f64c25817630923d5c7ab1495310e01e95649883194c32a84e0987f28e42658a569877007c01888ed018228aa61bc01f00624aaa5d9c355003e0d6401880bf08952afe5d98abe986b18d43a24c2586aa0d6425a844a98430d6c1ab8bf30aa1)))) (q (q (ReplayFast.packedGroup 6 0x138621d827308da0212176c08502760bb4580846d087704ec09342ed8276021432d898f09c201c44b982ed046a01c41e3835b06aa00cc00f8359077e47d42d786430a6e2aa422584672bda4ca40cf80bb069a242438f81611d1e139452e96f685db02141e3813b076e12f4176865b131e1384038897306b60d5421d856915b614c42d795b50a6d138609d8af8869f23b4076888b015a238210ac4732baa2f720ddc9bf04e503460dc85ec815f02bc5488661121102be64d8b2d11d90216042813b015e0d2454985fb15f102be0b183c700620584083801f018204ec1db84b709c202bc5158b790f8e1c7c48040af82c60f1c0188161020e463c00f80c10e3a55b405781ba810b138409d83c701a2021410a8b551ffd08561db83c9027613841e380d1010a16fc0b1803102c2041c00f80c1096e0cdc53a87c706920d2c9e98a2b24e2222c066834e83770f1c0188107076e12dc548890914522b2449d9249140903460b183c700620584083801f01820edc25b83c90b8a171c38f821501a21f1c0dd8b791522231c5148ac91276029c92344e182760f1c1db84b7003e00c40b180c101cd0d3e482888b11da5104470431f86ae02048078a59204509e627593c308c9039e0738337078e00c41a4816302c2041c5158c3b10a209e493842d98ca60f241e3801f0062087c31d8ad50d0a0b64ab68163018109e64868c0d121109ce1ad83570e82290c0a541b186b60d544aa414f9f4a005a09dc687078e0edc019801f005a0efc018813b0726053c3c181b10f8e138430a8c4125a62594236889703b61d0c13c81a5029a193c06285fb0b425e948578081063e403a0d8c783029e04ec1c981b10f565aec13985930d6a5e9c30d8ec308da5cf472c934f1c2d09ce0a7878303621eac09d80710c6a09cc019801f069e2f3c0d2887f034517360ae8a5d1ef23bdc8168f5c869f053c3c181b10f56225c09d8071069e0e4c2e6936703d6053441a81eb0c9d225e11086790d5920d600b808113e63ea21a7c78303625aec139813b06b60d6417e86a704c609940ff807112f506c6139813b07260f1c1ad834f0066007c1ac83bf03b601c453981b105fa0becb1886b70d721a9c0a688371d0239ec73f965d1cf106c6139814f078e0efc0d8815d09d506c609d8273021e20d40a7801f06b200b4013803106ae06c444b846504d609bcb2785f703fe552244ec94f0ad2157c573489784e6053c0ae8a5c836304ec139810f106a1c847a1878304e6007c1ac802d004e00c41ab81b108e61194137964f029e0f241df889703da17cc2fb4897827609cc1c987af821e1ebc7b3928d22d11ebe1ab8897007a1ebcb5c8fda912f3ddc6e58ef6836318fc61281b10cf2079c327483580e2076c1c983c70066007c1df86b52f4e16cc2d58261106e068cac78c4b029a105c73d8e7f100a39e23c1c16304e704ec1398a3708da09cc09d814f078e0edc44b88350f8e562c09d814f106a1f1c35a8071146e18fc1c98033003e00c49bb889d04c21e0cbd181a503ce0534701928d1d0120d641a84e0913b0f241db835b005a0efc9518ad50d4a1f1c2fd8a62912f01c40e448358df6298c0ed85fb07920edc1ad802d077e4a8c36087a384c209b41a642738276053c13987a3106a05941e38031020e1f1c019801f00e206d40e48a63189e17ec13c8b530346562405f8bb318965e94bdc48358f8e0f1c1df803102c2185427081db15ea1ab4235825f04b619e4272810b02b51e8e0a782730f8e0f1c1df863509c20584275814f0f8e18d453184e10c7e0d641ab847308ca097c135834d0d7a17ea139c14f0276007c01887a30e4a1c8441a816504e618fc359938b03ce11cc5ee8bd51456235a139c7a30e4a05940ed83c706b60d641df8031112e09cc353826d106e056c08582e31766312a44bc3c7006204ec3d18835062e042c62780710e42007c44b8467018228ac48288d30ad223da44bc7a30e4211cc1e3814f077e13943d1872502ca04ec41a8317189e2ecc1e38031021601c4019801f150649fc9b6483580e21c840ed8033003e1adc2d986af0b565e9c0d1865904c2563c5d984728f47053c1e383bf112e20d42c986a30d6e1abc44e87ab02c213ac3d197a70cb22974b7b89008f47007c7438a2b0f45227600f86530d5a27ac30d8e87176639647618a2b084223b244bc3c70062543408581070cf2058435687aa906b240409d8071029e308409d835506b6007c1ac8031164a194c31a846d0a6203045698a2b0a2a3b3435342a78ad22b7a119c2332b320a9a3d1c1db12011e0e31e835b06aa00cc00f85310a6e1adc2dc93688d5b194c31a8ad48c9f225c4c145cd86b60d54b40451f93ce252410589b481b70d641ab847302ca036caea8464863f108499884f50f4507ee30d8e74829f04ec038814f03f61c5c5b08aff04f316cc2fd41fb827601c40a781c9063e052a0e4c01f005a009c018835704ca076cb278b24829f18d438a883482770d5c0e4898f0c6a04ecafd8744827728444c783c9003e009c1df807325a605dc14b85e9131e18d432981c90d0e0d5c57a95df05e25e9c01e8fc70af239f2093c98f13be06cc00f8027024e01cc0bb865303920f241e383b706b60d641df83572bf6197c30e813b029e06acb0b8195031e1b8c2e3872f0d0a17dc19485f283574d9c09a94bc829f) (q (ReplayFast.packedGroup 6 0x14d45ec90b4838b25bc4ed820b149d036e06d8085018e085c11a81c514ee197c56a82090dc61664397420981b6085c11a8085018e29dc32f8ad5024e0d5459180db042e08d404280c714ee197c56a8127003e009c1048072846b29ac042835506ae3a5c1cc8e9a842f196423741c594d6071456a86ad0c7a1bca0e2c359077e29ac06d83c7003e009c1ab867317e63084238807302760714b0c8278838b2ca44eb413b810a0d541ab8b6481b729ac042835706aa036c74b965506b6007c013896b15e618e40398ad5148604ec57191f50aba2b4a0d9d5e90b39036e1cc80da8277021406383c9076e0d6c1aa86a30b8a16fc0c9853681b7007c0138073076e595404280c707920d6c1aa8e9b0276110c56a80db23ea14dc3518c5081b70d540428e9b2caa04ec2218ad5003e009c03981270ab2036c56984691619049e0428127018d04ee1aa83bf010a007c0138073038e0f248188f4d1f9600e403c867b0e9244b43aa91ad03da05dc2f641278dbe2fca06dcbdf1549021610b80848197501c1c04085827602140d980cb17d6036c1ad83570e661cbc32f80cd0aaa154413286df15a903365698b4715c5032e09d80cb019a11b409340cd842e021406582e70ca6076c06d813b03661bec32f8ad50cce071411a80cd152a2a044ab8a91146a23b431482810569033604280cd038a08d4018801f018204ec0d980cb015e076c32981270cbe2b5433383c705ce0efc23584e5076e12dc37d828b0c56094c51c8ab111de0a0c15ac2cd25790a2e5848909182a029c8284253846a07140ed80cb0ca604ec04281b3024e197c56a866708d6033417386fb04a6295c61f8b6a84a70a0cb7187670ed210ac413890d059a465a11ac13b010a06cc06581c5015e049c23580cd0df628f453e8ac9153223cc3158405059a029c21489692c4d071609d808501960b9c0d9812708d61bec0ae81c505162b345648a9904a624aa0e2c13b010a0d6c06582e702ba071411a945f042e270a145c13b010a06cc1ad835701960b9c066812708d6076c329865f15aa05740e282350aa2172ca2f8a5d0cce085c37d828b0daa295c4bb820b13c10a2e43d887d12da20bc071842109f108d64998aeb15de2a146068ab8838b04ec09380cb08d602140d982e7078e0edc25b83c903b6194c32f8ad50d0a057452e8031004e033406f86670cc6085c06d86fb006614f411a85c70bea0b9410181c504ea0c2c157813d0146038c3b3887724161b6454a8ab1159a19bc49f42358276049c065846b010a0f1c17383bf09ca0f240ae8a5d0a7a0e4c2fb85f303da1eba10bc0710875085656f855d15dd033609d80850366032c17380db0df6049c235846d118e22c446588b5115a22ac31584a3085619a443685150d2d032e06d898f00e208d404280db0a42263c0388085027606cc3968b610196263c06d80cd08ce3112066c085171e085409d81b30e5a085c06d80cc842f04ec04281b30df6168412b886505760b0416692252dc61f5c50b88ef124e19fc15a421581b604ec10b40cb810a04ec0d9872d082e085423980db0df60a2c5c780cb10ca0eb4066c89d12dd032e4179225027602140d986fb06b20d5c07480e30196033421084651256130c27c428b81b608d646188b50ad2224a10bc973046a2c020e4c3ff260e51a206dc13b010a06cc06d8b1f0e66036c58f898f07260d6c1aa85370c8a190c29a850f027602140d9801f00620d5c2fa85af12fe03140e487f7042e0c04992872c842f02042e6831e839300cc01380db163e263c0388357027602140d983550a6a17d48ed835b0a6e190c239845f0c0a183432282990e5a1ba413a82030389036e09d808503660d640e4828b042e076c06d8c4b0e5a1b9437095250bed085e145813b010a1ccc0d940db88760d5c038813b010a06cc14580db0bea16bc8ed8afe81b7036c1ab813b010a06cc14581c902ea1bec1ac85f7107e05743968473242a2d8423282170766032c5a282ed0c4a258c54642ed827602140d986fb10ca219c9128a8701d20cc41a040db8516072409d80850366036c396428b88760e4c09d8085036607241e383b7096e143c1e48033003e0efc01883570ca6197c5e7846b00e20a2c0ed82e7124617d456a84e5033e1fdc17680c1015e55b493b84e11eca3c2c2e6c0412ad1138601e90f52ad25632176c13b010a0a2c17381b30cbe10ec5e7846b0726143c08790f5078e0efc272813b010a06cc2fa83570b990a2e09d80850366198c32f8bcf03920f1c1db84b707920d6c1ac80310e5e2d542e2921d27a60a2c4af815d02190a2e018801f018a0f1c0858a2b120107261aa835b23ea164c32184170a1e04ec04281b30066007c1ac8357024e01c423684670e5a1ccc0e4865516c248742fa85af15aa067c37087f7051602ec225849d05da239c09d808503661bec4e2869d10e625b427045a1827602140d986fb0c422edc32e8285114913864508b8f1186442c45242ed82762b1a145c13b024e0e4c042830506c21f7c40183ff010224a44e28a28810b058c1768a9309c21c9c4c7808508ce1c7c09d83c7076e12f414544538c422252145c3c7077e139437d803102c20d2452e81072dee23bc482888b0516114cb7144e182c6021409d835b06aa007c01884e10c8622a405f8c370b422fec8fa45a187920d6c175823f2ed5) (ReplayFast.packedGroup 6 0x11b404288bf13fa2cc4544402780b200b40138085018e1ccc5b0872c80b300b401380db010a031c37d8ae715d6291431082850cba219445c92250fae5b8c4998b4d154100b6013805901b603940168a4501ce087c11089f9057a2882073c0db005a2ae402c8085018e1abc1e38355077e5e9c3a28659106e2bbc55084cb1d5100b602c8085018e2b5c2ff402780b202140638357004e1c9456b802d02ee24440a5402d810a031c013872501b62b8a013c0bf010a031c073871f004e01c4592402781ce0edc02c8085018e1c7c09d8655078e0d6c1aa801f005a009c01883570aa2593c36f826515aa094c25b8163015e2e5c076903281cf016404280c706b60d5c07385510bea3082073c0eb01ce036c45c89f9014a058c47d40eb86ae016406d8085018e1bec1ad813b0bea15445738aeb15de22e455c8621176e217443b8ae902c224ca073c05901b6021406386fb06b60d5c073813b0bea15440788ae715d622e45428ab90c422edc4fd80ea82770a341e483b70b8a0bac5fd40e781ce03c602c80db017e021406386fb06b60d5c23387290bea15445738aeb1172114c55040e7803e00c406283c7076e12dc0734059878e0edc1ad8355003e00c409d805916c203c40d68a730a7247d406284b701ce06ea0e2c0ed015e40ca0ddc355027602fc02c81ad0a6a05d41ad91f501e214e45398071010a0d5c06385510b962d845b686fb0376147c4e1950504fe21740568877118e071444d41ad86b204ec0ed80590cae0214063835b035a1a9c0f380f0835b036c09d80bf00e206b41048215182d08260dd813b017e01c4042835700b2031c1ad85510b962d845b686fb178e082443d923b0cba0a142904209810a031c37d81c513c226ec1899444838b021406386fb041219a4a2741bb827602fc038805916da07120d6c0bf06ae04ec02c8085018e0d6c2a885cb16c22db403886fb035a25bc58088c3160a276c1438669289e21ec4b687d702c224da0d6c0bf00e210b405f8085018e01c437d8621035a19745db8289112506b609d805916da0d5c06d835b0aa2172c5b081ad054e2d020d6c865244a217443b8085018e1bec3349445289e094412a80e9113503c605f807101e22dda02cc0db15ce06ec5758621027602fc03889670512192c04283550726031c37d83c7076e0d5c10b83370e3e2ae4577816311f612f4253911d224e3a7c1ee83ff100e1ffc3d387e7041e0e0432e81ad063a01649ee421781b606ec09d80bf00e2259c522820b13a2085c2f185f6842f021439680c6837704ec06d8ae7017e01c44b38a730c9104ee09d81bb01b60d6c1ab898682770d641ab813b18420214063835b0aa21b9400f8031004e00b4b27826f08ca0d5413991f508e504ee3a082171649036e06d808506aa08d4434813b162a14d40c989a481b704ec29e80bf01b601c42d78afe84a70f241db863f0c8616fa076c0ed069d08d611a813b017e29cc04280c70b260d541ad91f5006220fc00f80c504a601c437d885f0ac62c045278a01151a230c0568ac284a7021406383c7076e12dc38f80e6846b04ec2c989a5162a085e1aa8812842b25cc1058a52841325dc1058a56836302fc1c9808506aa0d5c89190371eaa44b42a69502827714f405f889d00e2300a078c0bf00e226fa072c085018e1adc1aa8e831d0a5e9a06dcb1500e202fe06d8085018e02fc072898f0e4e03c2072c0bf01b60d6c1ab8b871486071c04280c706aa1c6c5af8819131502fe06d835b06ae2e1c52181c704120214063835506b20e6405f871f0e361c5c5af84791032190c10a921d12fe0c0487440bf810a036c5c3835706aa08241cc8e9906b6290c0e381db018e0f241e383b70066007c1df803103621c8439382970cbe2b54342829b01ca04ec43485f70be607b4a2e8217034e08d4874820d05ca49dc3cf9577017e205cabe907a842f0214063865f078e0edc1aa803306ae063c10b929505c25dbcabb80af2239085e04283c7076e0d541ab90e92ada233c4d68695223904ee0728085018e036c0d8872107920f1c0ed835506ae08241cc8e990cbe2b543428727170e0edc2fa85c70276085c16f8990842f0edc1e485c7010a031c06d85f506ae0d541ad8a43038e0f1c00f83bf0062085c859823521d20b9493b8f4b2aee02fc40b9338846b27d42ae8aeb13f20b2c4ee4217876e0f242e3808506ae0d540e781e12c1243a44fa81f50aba2742072c085018e036c0d8872103b60d541ab820907323a6432f8ad50cce1c9c5c3835b14861bec18a8819163e164c2fa821502ea039409d41b186aa0d5c042820907323a6406d835b170e290c0e381db018e2d7c10b97a70361085e5c381c706b60d5c5218b5f010a031c4a982158c8a0654bb84209970e036c10a85930bee08241aa80851d3a076c06383c9078e0d6c1df8357038e290c40c8b5f0e421c9c17385f303da197c1068ad50f421a143cb92da842b082404283551d3a0d5c88d80db03b6031c1ad88690bea16bcbd3912d0aa2150c5328acf15d61bcc314872705ce291410a88b90506199415d82cb132227e2104c355010a0d5c88d80db018e0d6c10488690bea44b42a88543133d08261ab835b0b2608244df831514862c9a104c0850412036c1ab80c706b600cc00f81a3038e290c5af872705ce03c44cd855d133d08262c9808506aa))) (q (ReplayFast.packedGroup 6 0x18be22f8fc48c5707fc2f5462987ea528441b45878b0e1fd2312c01b27dd188e1fa949f0c4347241e84615850e100216bc22d0d220b5a302c39b266d17fe1d286e510b25bf42498491272517c633d856b0b2d173658393fe8807015c20143838dbe1cba0ccc13f03da0e0a00fc01f0331092600f82488b4b007c2d240d9803e03622d0c01f2e5d037600f80dc8b33007cab74559803e467a2a2c01f14cd14fe00f89d2833b007c0ce4539803e4d92290c01f1f7d147e00f951489cb007ca2944e1803e50aa26fc01f27d1129e00f91028943007c5704197803e065a1e8c01f07a1121e00f9184806b007c01a446f824601b2229c57f25f6496c8cd443b8ffe5482216c3a5267510ae26f80ca83e3015caa7406d8f2e281c9068e3123f64f2ca3584a103e201b2214c0452de5109e40084058e961e5c71a440383fa16142f8439583ea16149a3421d90c6201c41288010fba0e5434884f5067a087438985690ac60d9400080c687932134af042818afe0a021e3c5090be50efea4d934c876f07cc16c43b3838e05ea1d6d39f13e21a941adc74709710d6634784f3107616721abcedb08010b6614f8485028a41bc3ab87750f2e0b6407d43558b0a07e4a25879b23ae1e5c3ae87bb0f3e211c9e791c720de121c107955b0ba6050cab8833d2a250d3e2429282868307741d8928286630cf4669431f8a1e0c7601f81cb0f190c562108041073651a2189d0fb0ead0c361cd89f285ef20043ff87970eaa49a2176c94b0ffd0b9e1ee94cb11010b7e2c482de85cb1a54170c5152cb253aa16fc5f5019100462c281f5240a1204008966a85b3003c0ec42358a2e072c11a42b582422012153c683056d0a2e1cc88488513010c3c7428790021e5caab42858a8632e2140d5f9298909e632b96ce84e71b9440a4255879e0eeca0a4253867a084a128c123236d08d62ce817b0596084a10ec403067a409a10dc6a32685085e23384e8842b05c40d34209834606840b886470c39071609488b28387598c96141bf8436087439a41bb8c8e0a3c12641b1837a24420d6c7632be506a61e5934082ef4b047e7414d828a0fb408c91a88297191c576413b80ea126492b41278c864a5a07ec4172a3503c61cd840281db0be4a7240eb91663a3c24c8bf881cf007c9de89d31581039614781952b5d033600f81bf038600d2065c01f253a28fc37a40c787ba032c43140bf8c6e10fca8d40afa92624445f740858072153403e4059af26523a019d09f0e6500c617b956c805b33e467b855f18ed009e1658698803f0d5c00f803306aa0edc1e383c9010a031c05f80270ca600b430f805903b601c4390871b15aa1a1423684b7019a0c544918b1f0bea5cdc018819e80b300b430f80af0b262f3c02c8ad2819b00b40668adb0c5e2a42066c02d0c5618a454040af805a187c0138653017e02140638355113e2b5402c8ad3179e1a8c2368af90c562a2202cc02d004e02fc317846d151100b60138085018e00b402c87230e42292a02cc027017e021406380590e3a11b416c816301cd01660168a5300b2009c32980bf010a031c1e383b706b60d541ac835708da197c23584b7146a28f43978a39080a128c90e8651084e44747508e9f141a203456a866b10a6049c2a085511489016601380bf010a031c1e383b706aa0efc393871b147a294c236846b096e28d461f84e5094644c2016c0bf005a0a041418071112500b619b8027017e0214063802d0e2a1c8402c8c2100e2033202cc0270c6a225c3298085018e2f3c35180e50b7227ac327402d804e194c05f8085018e0f241e383b706b60d541df8357005a087c31d8ad500b21c6c342846d08d612dc27280eb10d217d42a887f701da248c58f8031806208fc17082ad015e06c440b894d223900c61e38027017e11ac23683c9043e194c31d8ad50d0a007c018956d0182021406386fb01fa244a076c3c7077e13941e4821f004e194c31d8ad50d0a02fc1c98085076e0d5400f80310b8e0b7cab680c1021e03f407640eb804e02fc2368071003e00c42c9831501d60b7cab6887f018103b652e912900fe3d42075c0270066007c018886103460b8406094bc80b3016401640db889e4ea202cc21f004e194c31d8ad50cce0cdc05f8085018e0d6c1ac846b0e5e188c093921d017e009c236846b00b219441ad83570aa20f1c1db84b7010a0d5406d913522463abc89d844f08a203ac277912c81d72ae450d85470a8206a206dc0bf004e11b423580590ca20d6c1ab8551078e0edc25b808506aa2b8c2a1853f0a8a3a5488f911d01b6286c4588a7d061a033cb1940db810a0d541ab84ef223501661ad83570aa20f1c1db84b7010a0d545568a7915322a84251911d0a8644d2016c02d004e02fc06d807108d603ac02c895a81b7009c05f846b154900b62268337004e02fc0428033003e00b4038846d01d6036c49181a500b22d0a075c0bf004e0214063835508da039c1e483c70e36076c329865f15aa1a141db84b7077e139403882e52b6a2c7c54e85c7029a379485a90b909de265a073c031003e03141e383b7096e02141aa81c480b302fc013846d010a01c419b835b0066007c06d892300b20694a2f820b1399036e013808506aa25fcada90a9163e053202cc0bf004e11b404280710066007c49181a5153a157c57589f905962c4a016c027017e) (q (ReplayFast.packedGroup 6 0x1d147e7485f803a3bca42ec07527760f42429d5df27ed21460d288498a122b62285c50b006a104c050483f84d2244458148139ed2204c7b6483ba3a21e3a413c74b22091cde2c687468e4f1044232458780965afa163c23f026a35ea00ec2c70e4e007409780a307ba0d4c431806d100115a6b3e902b026e06d40b244bf874a110472d8805156e0654312446f85561a12163c4bf003a1c9c4d3801d07ba15a4237886280db1d2c03c80050f2e281c906946b058e01b2237c01d025e20043a58079000a0f741a992c108de3e3a0ccc3cb033115c603d874f239e1d4457285870f1d15a601c83992bad12fe00e812f097e0f7490d44bf897e00741ee83992bae00e47c4412faac215a496085690ae200740978727002e048c7f74727ae2e0072097c5690ae2007409783990e4e043c39b8f93047e201622080c28e6f047c7f74727aa020072324c64926391b6609a97ad047e592a32ecc0717c515a625f9563097e15a41cc886310021ffc3a587e72ac219747c4801d025e0f74aeb800106fe11340eb465da7fe00722b4d5610ad1192636c95b08ad3007409783dd073212fc7e6886310021d2c9738f8900fe048c08c865c897f59c400e44519916113e2b48d9c86fb0f5c888437b83c25bba173c6eb0ee50a8e0f088128517146420f8360803b0e6400e405bac2e057a00ec2e700b61c9c00e8eef2a7e200450383dd2c4614544138ee681f30f5c2fa864880b704bc1458ef90c36007407c839900b63bda07cc3d707ea14fcad0848920ea156441b922f1dda585c9008ee9053e057c51185f51df9016e3938ef9003a04bc1ee805b0cb2382c62581d7082e52a46ff405b90c61ffc3f388010eea04bc023801d0e4e3be41eb83dd1dde016c1bf837d000214f4ab494690a1e105c23f89c128363bb477484852c8a3b9c81586bb097d016e43188010fba1ffc1eb812f06a6113402d81d71dce52ac20b941b1dd2121407c925283af40ac700843d0d6a1aec11d8af508e503e677487dd0eea3b9ca5f94ab00821cdc20b81d7138203e40898eec80b7113c228844d100e1cfc400877507ae0f74000805b06f655a4a3485190a22105c4e0941b08e63ba432d84850ae60734151902b1c021ad43a142a39dda37e4773811305464a0a1bac445009e0dd4b20940e8e4f4b0400e44af821e04d42578691002d1ab627796cc803b558400e4669821e059231bc4412cbd007677a801d05160f741a988631002281c2bf94010f8e4bc47748ef70d163bf22c3c6372cd107560d886c90151007600e8ef8818f1aac184401d8ae23bd409783dd1dde0e644318801100e1dd43ee87a726623b9c00e80c70a7a087477681d503da08342af836506c2000c20b9541274e3ba210ec23f026a35ec061802f082e58dcbd641d587320a2c776821d1dfa17d43a285eb1dee465427786691aee0754695401d80020024ab494690a1e105c9d38ee92a823bb409a801c85171ab42c3899905163be22c3c5870d5b558477d45878ae20e641ee8543205a3bbcb0893f88ae310b40974499803653ea249c58d092511fe2c59640855b1614afb41f1819a593a097c1f1025e5584775427388fe161a0bcc1791e1907c6ab081f10d5a04bc1cc83770ae220ec15680490b26186c1d282731bf63bdc52f873884e720bc2c484f51dee3bf41fa85f504e50ab68c888070e7e20043c5881d08fa13bc02483a52e2a105c40284ab0d0e043c41785230a1e01241d2971507aa4bdc2c485930c3637ec77393150396531408a85751dda3ba44a18727055a126477e868502121c2c2f081611b2520ee0978a591ddd15c641d812f1df61ab4417850f0732509c403873f039615c241dc12f07ba29647aa88358a864e6a0f8c835039607c241ac12f10c620043ee9349103120be1ea927c904b196c39648199dea4b0477746ad8d5a04bcab08ef8901b3dcc9608f54825f209440c880d07320f7443195d700fe20043ff8005000200e409181190f2e1d544f18f851f5204bc7cc4825904a2062413c59d0d0e40aa412c80d07320f7496083a510c6575c3ff800100721f9c80b837f08821134238481990c61ffc3aa88010f2e20341cc83dd2ce2575c002800113c63eaa409c5f52a1120361cc803b280503d607a93d88de7024437948038a1e2ada3fdc44729a51f5e247958a8f8f520cade443b939610ea3d7d73108f11eae351872a81ef04c41eb80f70d311e3e34a946d104106be3a483f500ae1d543f3808927b207b409f85ed035e4ada3c1c4f325a11d162c492728e8300ec27a92d08e6b548c80d47278bea1a8c36f872f285e17f61a481e28333015c3aa87e7011206649ec40fd89ea100440096470bfa143c07e4725940e4832391d27b0eb91c7e04f810c8e2f11f427792452a410ad621082b4850b08b414243958a860e52379c113077d1ba6089892c8db31adc2fc46d58c961fea356c8630a2e5d120bcc03f024208b40bc822d25e90bb617691908d4b162432583f50b8e0f4417d86bd09225c940d343bf80ae0efa34ec4372d2d07c61ee81f08d3347ac34bd10d1506594a33fd60b29d519be1fa82728cd72a7c061466995a24642325c3f50c95124e24983d08cc33eac32ecf9d2bce3eea327c1e12b35192e249859107a119262c4933e8c8b1ad477f95d08c7b1aec619463b849209d231bc50f1a5904be04b812f1cb5) (ReplayFast.packedGroup 6 0x1d2481d8417083e1064007816902da1e448d3804525ca05ec7a29089021e04d4989948b2ed20a8414e81410451228602d850b10ba228401e886f1f5a430cad183e3269e51a4a579013082e200402292e50e96519c83148a18b123f24859911d0e8200ec907912503da4b442fa8c8d09de447a42ecef11e965d94796450ba582142a39cc9110bd5142e39c83a100c2542c39c88a107aa28741d0806125be47c4291852907e60e240329235009216249db934b03a6097c12c825b05262174093815b28a2059409e86ab0a1600cc3448f6d209e3fac8b68f3f213922861ea91f10a4614a450e841707e60e841c4806500c24b7c91a80490b12164c30d885d024e4f24a2891bf08c202a40e381d305262a0c0b2810f027a1aac019850b0d1222847f990dd1c663dd2450c0330a1e22844b890e321e6407a285c3f30b12142a450c03307e6162443e8f7b0d12142e28592cc90fb13bc23e928b2a411ce602d8739218221f47ac473980b61ce48618fd91c663d6a39cc5930c3601242c488a107ea0e9441797150a460754b2a93150e721bac01085f3155602a2450c5930c36016c02483d5113a22bc45583a5105e226c97b97150a1e4ee420b88a128521d2c400931b11621aaca9091590bea0d241c148b1a8521d2c40087510f22548481f94c51e8522be7098e731c763af4456c03b09de4b42455c05b1de23d7479681cb2a4222a640388a58f4e5512450d01321e6431244ec3df07c63f6a44dc049074a10c4b8a4897911a0efa44ac1e10b120a8c2fa86b7102a0c2418086df2b59220e278847d28e51ab6400881d0d5922060918cae90db577c7a64853807a5ab23e5c12302323e6a317c1570c5d1ef695d809d006906b61ea824f0c8e14a4a7c417f845a240c0bf81ad0e991dde2a693911f0d0efe1eb812d077d1d9601f822d298a1d9405947759de63cbc78e8f671e12146c0898091298a1ddc4ae472383c256ca34ec5bd09ca2a7a335c40908950efe247930485af048419e869124c21f2c16b434188423e3207dc03b0072405206dc3bf1296000c995405b81f6016c03a853f01b5016e00e805b1e3a0d0407d80db07ae47aa1a0c0fb00b6007406d8f091de622040f987570eea1e5c1a095a101010d06089829f068104ce08d8f1c81f7016c00e8f6701f61a7406d804b06ee075a07dc05b01b60074784869d1de603ec78e848f025a4b2c7b6866b02660202335c33d00b600744368ef281f7015c1f2801d090a02440a2934d077e1d5c0898775010203ec36081e10536537419b87228c074c3433542298c0608a43de469d81b6016c00e83771e5e214c9608f4c8a9f04fc14d96a286ff472ca6241118a9a045c803405b86fe011c02d80db07ae00741bb85892582075c0888fcb1fca0e5c2a78add2835153e00e8f8d1f425b2c441848528ca143c3a4837b234e5914040411186ee036c02d837f008e075c96083d7003a0444a0d8133082e0204731854f2061075e09b96610d3a075a088c0db258200749ba932f20fa044481848938072539a445d015209e20de0e5825286ff036c00e92c1106e0dfc7e54837a5820dfc00e97a91f5d1386832934d219d129e1eb85bf1c5e12da0f1d3751c7d016e06d801d2b42222c0f1801d2b4216241eb84a720ea1384960922f23d6016c7e584a9265d016e1fa8489106e16241eb84a709c20074a6b874919ea220c02d850f01f1016e71f805b1fd5222e83a858907ae129cad092010102138400c80211d7e2604949833d130a05840b1925d256e492cab54883803a5b2c858487f83c63afa1bec3d70d820df471785be90cf4764129485fa056380421e86b5254d1d6604b812926dd188e0ac88568a9f04749974425883a109442243a98c96188a1c0c4cd29e90b562788f6c81e746549f640db81e6036c16a801d085a09cc86640db81e6036c1c082d507aa015c1f4801d10f24cbc3ab811f0e9650a497b9014870310b416ac0f301b6007416a9375224d0b5607980db05aa0dfe9ba801d04e642d216ac0f301b6007416a808102464cba16ac0f301b600749ba932f023e046481895e720f903ce079839305aa4cec1bf42d581e600741cb8fca81e703cc16a837f90be007443342d5803a217c079854e843b483c85a40f3885a00747f1885f0eb200747e5801d269e3e34025803d0b1201e49ac87510e921d3420b879b0f92469c3f387df25ca2bc410e8fa10102046414f96ad2a8203cc16a83a903da023c0048feb191a03141c0837f1fca157c2668cfb031e324a439c0b5003d1d663ac885f003a0e5c43988671f9521f60e594c3105d21ce3ac8393003a4cec7e547598eb2217c00e842d10cf20bc28793831f5d1fa65ce8163199d1d6642f801d0a9e17d47f18fcb1fd64d3c01e8f8d00f24d643a8874d082e1f243ef93a7043a3e840408119053e0b522f6cdcd0e224f540d0454f9f964dfc7d74547827e07122a0c2fd2d2506e62f681b910c513069fa93688673017c05742df8132025c24d428b80ea025c01a40db81b600742168f2f04e7072c02b854e81b70ddc00e8f4d2bbe3d944338081003a386470a805707d20d4c43c886d0eae1d6419c833d06761f7413987e91eda0a2ca7a84c105be151c2a080db1ecd21b602b83e90e471c8c43c4867803a3d341bb95df11063c2402b83e927ee3cbc10e8a7f0fb5218ebb185ec90c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c0b2492f9f764b14835492d81ee086c2c48061009624ae495935090f30d8ca46800110f23bd2495c185031e00d41de85c2924f03dc10d83f30b12527c4939350925304cc04049278476087c9c4804b030a585c0c785c3077a025406c930e843703dc025850d124e098c10d492781ee0fcc2c4949f1247012c1d381cf03a224147388274920b018448243a780960e9c0d2421b9af600bc04c81a500e2086a48ec3452cae0c9c9f6421b8436030a48cca6911c2242210dc58907e60cbc12d826b293e086c221861d02ca1bb4b2b85ee865f0ccc19785ee922f238453440d1a93e49741a5922723260342470c91711c23dd248bc123022e4292489c73314d213cc72a490d8c7e48b2484c93117962efc5e6910b1779241604a8461222a037a481cf6d22ce413c856912e920323ec7b281211e1123ee091811d208d04ceb7381331ec923de856888485ab3d9416a8f6691e74d4c08348ef813210cc06248ed975a5b445cc48e782ba4c3a472cddb1bae1c146c948e182363c9a46bcb912d06306232ecf4314d213cc32e48d3ad8a3c4c0908f749197232c27984ef226e43d47ba48cb91963dbc87a9130919f32d467f82cb19a5232e27a905b1ef642b489e48c7ab524e2496f437f8a360dfa461c0a1006922fe34182b28d5b1ab48c848b9a32a289c15948b582b21bbc27448b18e8a2a9ca05486790ce3222450c3332859222e9a990ea90ff3fac4a5916c90cf32543808c9690c30e4c0f996c6906f1164230821a8f970f542df4783889a13523bbc1212e051dd608d894a8d330f7ca77460da1ee5a9c8454537a5823d6a203d5c728510dfe1bf84068a170e8c96f44ab874654e21fcd3c91f9d0b5e022828a85430e6c9fb416987c63e1207bc5890a1605a415093c90a920b5c1eb88f901ee0fe436086bf0c1a076c29b85be87f3020443f83f90eea00f4088807d0e921f2c7d790cf1296419216bc16900c20e8c96f845908c211341f995390a7a01942a493c905420b5c34c877704361e0c255968f219a435486790150fc311f4278948689573bcc7978f651eda3d9c784851b039613c41f6847d0842101c3f187db0fc21cfc3fc91cf0ade135437e84aa8d330a8428590b51f9638cc7a642d782d201841d192df08b2118403283f32a7215249e482a10a16020434c877704360b5c41b90cd21aa208c867483788b211849e4851b0f964d440e98945052e105ca4847cb8a361f2a408cfe3215a3e323e5d4290ea21e9c3c894c511150b5e9e48ef31e5e3d947b68f6703960b5c78493c71e3a094c08d894b0f3d1dde2c982591d86385c0fd81d30a364d44b8e4699810242d47a68e9b0436072ca148867225d1816210881087f3020485a8f4d20fa44bc01d8117067a072c94c807c854305a42c9861b05420f5c35f83f902d20a8447c83d70b26186c030850b27920e8c2a4869925be118422c821b0f961ddc878807d0ea21d343d387df106e0e6c30294d92bad20de7d58fbb106e3f523e5ceeb1dde3bdc77e804380860ff628d839b2a6e0ff21fcc16905420f5c2c9861b07f21afe09c83f3074615241c486be87f305a415088f907ae0184285887f27920e8c34c92df089a0fe44a890f1095201e43a887a70e924b443e590b91e8620dc89e47cb9296377a1fcc3f907c60e6c1ff88010ffe1f743fc961b1e2a3ce44308f3287f33d5c7a884a91e563cec78c894b03961e7c12942a18b26186c0b480610a160a843e583f927920e8c2a492df00ca118422c821b11421e0c44088b0916711f4a43488187364d3c4404783a7921e0a450cfcd1f563f3c7ea942907be293498d4883823e220a440d37f1f090fe6150895107f121860a2954c87f30a843e585930c3605a4030850b27920e8c2a492df00ca118422c821b07f21e0e9a88135278e074c1a38a8302c90fe687883f922621e0c89b43f9a1e20fe23e5c2a102d2142c44088a110c222c42c9861b00c21f2c1d1854925be118422c821b007a01f43a58801073632bc0788fb890c3142c0b482a1110222847ce8fcd1f563eecb9587510e961e9c400920f0396094c0f6952110c23f52450c9510b26186c03093c90746152496f846108b2086c45090ed20fe44c489b8117045122861fc803b2152418485c90bf024608a2440c2a102d222844a893c7110222c64378fb091030e6c9a78f8511023e1a457c1232b71228615085930c3605a4030850b27920e8c2a493c725be118422c821b11423f347dd8fcf1f123f54277847d0d22474a450d0f100f21d443d383f921da44dc12981cb216d0fe603c874b10024b44a9084f522790a862c9861b02d20fcc030850b27920e8c2a4953925be14f4226846108b2086c1fc88ab11420a8477548a1aeca3cc478a8f3911423cca455ceef1e9e3d5c78c8f51114312040a284d687f34f1c1fc82a11e623ce4780839b09ea5712150c04307360a821fcceef1e563d3c7ab83e3039622a498d421b87e60e2403285f5244e086c51642a18a36072c1fc417382e60ef401a429da1123cfc81d422987c613cc4a594c882d305a402d850b045243047ac911b0a36535c4a28751082e03dc3c889c120765314040422980b6142c42e8229007a21bc7d695a32d7108a67e48e33216505b60608f45038e18920b4c05b0a1622848608eb31d6e3f5c7ac914322364dfc0e5851b29ae42b44a291c10ea2) (q (ReplayFast.packedGroup 6 0x3fc19a42c192925b9416084eb114e0b2c66d856719a9229e68985671a1113ae65e8567196d0b066678cb10596339a158c101259903be07b804b05620b044958061008e03bc0c28071296e4b7c3ce80348583012c158956d01a217d41f98589058205840a5828d15da19341a696570c1651541358327124e17ca160c04b056255b406885f507e624ac07780712a72176c68a8a6911a62e945d5856717390ac606885f500c203dc99e804b07e6229c51582b1066e0584495807120be251c96f879d058213ac2438c1311da5b941148be889d723c448342c1838e29a416088ed09d60f3424342b18096229c51580f701a217d40ed83f300c2253449581d100e2073ca9c85db02ca0ac4463821b02b229a4b729720914f03dc06885f503b60fcc030894d267a012c49581c703a201c40e795390bbe176c48988a7066e49741909455058224dcb72896305aa2404a9e496389ea13cc7b78fed12a244c249bc937292e240410987a7100e10041ef83e31fda03c47e7493781023d0c10983df06ad24c66a88c5d17d236a45ba8b5a858329a410988d317ae0b043d0874b1262239c03d835f1ead24c689794d71ed9244e0a988c6914f011c04d95c12e1e069a04dc07503b60fcc030894d0b6a121c875810301360cd4b0b40d180c203dc023804b0b1216fc2e083bd0772487c0688937027a05740868965027a026c07f816307e601844a68175093201c4b0b92df10ae229c234893112265b92498cdc11ab631ac5bd8b689227244c6c68c5b16b22dec6a648a7914e258c72a89312dca244c6cf496394d224ec2b38d5e914f229c4988db6914f35bc534410d87e6229c0869195117217bc15781fe926f03dc2e08061008e259407b85c1008e01842c485bf243e0ee41de804b01e625ac495c0f7070b011cac840f387e601844a680470b1254cc07984992c2e0cbc49b810881e70fcc083810b114e2a9c07940d181ee011c03085890b7e487c1dc83f3129a012c068813d02c60574399872f2ada1b9c8ca86df2aaa221c4b140d181ee170402380610b1216fc90f83b9077a012c4958345069625940b0806107e603441c2896b890e01c43ce92de870b018402380730932229c1c240d1aa66041c06884989257012c495956d0e65259e5f28b9104162ee2495d73f01ee011c03085890b7e487c1dc83f3129a259c39781650dce056c541826f125525a68ca8a272401259e1f98061129a54cc39786e7232a585c24c810a92cb063ca314963ac2e126248cc9192e4124c672a96e50e1224ea491d6e51bb11eae6b28c471ab2359c6068d5a8c1f354c6aa8c3d1aa230346a742c197e22f441628bc0843724c45de8bcd05822efa025c21b0f56248c2d883f30bea2a7c27280f7048a184c30781db027616cc0258963040a29a447088d49247086c2fa87ab01ee0914025892312c702ecb82495f99fe33f43858cd29247086c3d5892301ee08ec0ed83f300c2253478b95c10b12171c12285f5009614344b18165069a394c4af44d19a5e1344698496381ee08ec0ed83f300c225341d58245009614342c4895b05621a144afc61d013210cc06043ab812e0eaa4adc3f30bb612aa491c0f712461eaa114cf4314d202041cd8fbb045241aa491c18f26a122ae67f8cb5058a331a3d5c923021e4d440e387ab04d603dc02596f900c24cf410d85f507e601c40b1815d2a724b7c2ef85db089a0cd414d82a724060adc275860723725c1420b942512b6069c0b388aa9293253c4a448ab9a2a29a4455895da2da42747f5844922cd22ae4ab88ab1951256e2438a2514d226cc4ab81f31fd5255e0f98ff910fa3fca491c0f700965be42c489af043635ec01781a70b6a4b3415385b30186105c9a881c70f5601842fa80a307e605d42c980712a724b7c2ef85db08d2197419b83251245254e48c8c0892474f2449189292dee0f7c48b84f3204e1002491c87f12322df45e18b19180218c4b1c49199bc6308c60f487f84261e843cf874b10fe239e03d8f7b10fa3dd232ec919066a056432e47ab81ee16243d5821b03b6248c9a89617012a018447349098886030a32ec94f0cba24a427996f68cbb242432e494f9b324bbc6ee87011b29253632c95d29293233c534465d8cba0202495c3a3118d1eae1f988088e571eac9a1872a843703dc2c480610436012c495806126a201c496f894d081203dc234821b016e16241f98949293e098c051850d02ea110c30e86ed0d96121c65d8d0d0f1209fa4a6d35100e2086c2c483f312920cbc094825b123a098c087806125be11340e380f7267a14341f98589279220dc23c91b923ce181c45c894d129e24fc45582d500f61d443a487a704a621fa455c39b115601ec3a887a7041a094c0f98fd4929f02047a18a69073613cc635907320d525366b7894c90ff21fc84e494d81023d0c53484f31b4924ae05a892a870b01841f9949f10c60e14915494981ee012c1f98589293e01849a881cf03a201c496f846104ea4bccb9e84690d9524fe49f94491af124fe49f82cb058a35a249fcd3f0582352a49dcd631be20b146be4937855e22e2499c5bf0b820ef400f406380c64c3a271d5a911ea138c0e0492d838207fc2f7421f843e0202493d49108e5244e6a28d65057a35fa10fc9131e85086e1f98589293e03dc286821b043e0914493832f125a026430e86ed0bde) (ReplayFast.packedGroup 6 0x26144a0820b12f10386bd790750699031e5c4892c80974f2407b804b018e011c0f095db1e2e0fcc49581d101c20d0c44540e181ee143402583f300c22534063892b067e038436c804703c2576c151933d0b12164c1858671074611e4a9c92df082e1024462844b0bb6090435e81a70b8e0c040b3829b1a2a1124409836b10021d2c473444988920e6c4ae433f808e0784aed807502560cfc120818526a61514154815302110cfe095804703c2576c0d3830905fe00bc35e82a911e60544b0b430b81ee011c063804b03c224acaed83f300c22534286807125be0cfc49580f7008e031c02581e101c20744aed8f1705760fcc445830b19fa334c91f8cfe867f1af435595b681c303dc49581d1008e0fcc030804b03c2031caed8f1705464cf415d81750b261d0c4ff87ab237e069c18483010746222c30f8167021e04ac14d8ac106560cfc237844912ba0e6c3078ccf01c22cd44858ce0889344dc843913d08923f52237c4eb0e1a1bfc66f433f918e0cfc59b88a318590cfe463833f0cc908966388c6f0dfa31b2063d3c901ee012c23788f1018e03dc1f98343044a076c49581cf111701844a683a30e5508960f0858911161712063c0f70096078423793f50a560fcc4788af500c22534023933d03c214341d19705044a4b7c11f81351bee031c09348f1808e0744ac848ef83a208dc1a3829891975dd46eb446f81ee012c465804700c2487c2db83b907e625342c483a300ca1cac96f84592a4a1bb423748cb81ee096c0238061243e0ef41d1821e918b1624a4f85c10d7a5e3a3e8c4910fa1204e4099359225d22ae1f9806507121caa38fc8cb18561c7a445d5a5125921d600c802b118a1a2241bcf1d1eca3c244f28ef28f63449c2789128829b24d42a696cb007a4124803814d208d1eae3a191b9034119c633889350a9a221482346718f5613d42798671146621d23d5d5bf1e4e1534806436b86d60ffc1ef905b22f24d3c7bd46339bb637643808d9284631eac6e4863304621ec49128c6b286e2da2332d4df09d634043328cd28e574e249eb82748e3f41248b086052251135e3818d8684f7333c65882bd198908a666d8ccb057a32f2112c061074611e496f84092601043604f888d0dbe1caa025c10d00c203dc023804b0a5614b4287850d07464b7c22c9301044a20dcb8242258b26186c70b889f2e3a3b0a10fc3f300c22534023807325be061c06e9616821b03dc025821f021a03dc023804b0a5614b428682250bea16bc2d685ab02c6222c0b0894727920e8c11488ed115624a44b188e084530204b728f4312620f7c114840110021ffc1cd87970eaa24ba112c10d07e601844a680f70b122e240b18221920a35ec9a882252c2d043608680f70096087e0ca9350821b03dc023804b0a5614340ba85890b26088408685f50b5a16ac445827b043e536c8ca82a7056e4b343338a2512fa009e4c28027135509eea589350843f256c4a493c92dc90436110810d00960fcc094827b043e16dc0f489a109c9087e1f980f7008e012c295858912d2536c03093c92e0a46fc10f427b81ee0884a9683f300c22534023804b0b2609ec35184d72a4a098c30d92f32ef207fc4bc44d7808e23ba13dc22107e601844a680f7008e012ca17872f0e66487c36f9525013246fc062422181ee135c025410d81ee012c29582210bea16bc2d685ab04f62bd407b890507e601844a681db04f654b413a850d021a17d42c989af12b643ac1d182a72a72177c32e4221809603dc2c9871f2a5a09ec47882210c3632b404048f181ee24141f98061129a162413a88d3865e0592445c3f300c2253403a92f302191c7e07b84d783264d4218dd19512590b1600d9604856329a4b7289232ee6375a086c0751115041e5d78bab0e062e8a07fc901010103ce08381090c9a1262077cd6b1a9a0b146cf409b865e4792025c04b07e603dc04d80f3027a01d407780ff0b6616c4272971106361b1c0d086351515040e6638cb5057a334a07fc04b01e604f403a815d013603dc2c4804700c224ac07f81d1283a5e8c0d3802f021903fe03a85890b7a0ac424340ef809603cc09e807502ba058c04d80f70a1a17d4b5d86af0d46011c03080ff00e24bcc07740ff8a1a0fcc2c48e0f26a6187445c871e81e7026c02583f301ee24ac07985f50b6616c4969804703a201c4bd181a700561394986847881e724ac04d83f301ee03fc0e8807101e624741a640f381ee011c02581d1039e0fcc2c4949f01e628ac03a92f312260592079c0f7008e012c0e897a300c24cf42c481030b865074aed83bd01e6480c6568bed279208a2081c0f725be479c02581030f3a1b2c2434103a3ce03dc2de92df089a0fcc2c480750ab2121c96684e5020611ec98682c1010229a47a18be509ae2c7460c8bc92f1a2fda453c03d26210b065f28bdb057a2f2207fc92b013603dc1f9858900e2073c07f8c49036a17bc553816481ff03dc023806125be143436592f3106d03be41b92de81a3103c20584728137012c1f980f702ea01844a680d10bea03bc09e816302ba24ac038953925be177c2ed809b182603fc1608469114d231e6a58c591b162dec5ab48a789d60b2cb728b37196a30b45bd8cea8597233c1658c2919a2303466f44eb997e2cec6778b7b18610b2e1658cc1184e303465940ff80ea011c0c28545006a))) (q (ReplayFast.packedGroup 6 0x3d6c0908f068e270cf432d8867038e094c3d287a71016201c38986912286572488e48678e86011c0d2850910ce36442af8d8e91672274a774563a23a40bc09090e88a8b3404669870119fd0b6e7ad8f07022a3c6a14ec0cb0b12171c1ea95c1296e170407b8047004e016c16d86cf0caa2b042ed854502c60584193975d0212181c3d5829d1656585c0c280dd0e210a7619c8f17008e068495f929100e60a349158393069a113423386d9053a2e342b1854d173e40f22b1cf5d1eb23d6c23e94328a8b52dc023854500ce158c2f1d4db2e9e43a40408f3d12a23ef22a2c33903421d0c2a2895f0b93258cb728f59228a446c41191428a8b06843a183390db20c14095895f053b258c7ac9145053a3f5a16dc05b01ee009c06585890b8e0f5419c95b11e2e52dc02382db0a8a019c1e38563830a00d44978710878f16240d388c1078d15162c492bf252207c45bf85f28673452c8a98f63224a456448a861f09de11f4a4386d920890b6e07b804701963c5c16d8d1485bf00d44978c1108e90b6e02d80270b12171c1ea95b101ee05d43a187ab034e18e428492a50be62a9c0ff846f0652536cba790e91e7a43dc7a188b32045032e07b852d004e016c19c80cb03c2066c2d781930a1e112447c8ac1067a03bc0b181612f0e3ffc5a8810920e224ec48880af12520e4c4b191f70ac63752077c33d01dd032e02d80f7004e143c296852b06722b042a286550196058cbc383272eba184c16f824100d20b6ca17866502be128216dc525008e0ef425c826f02de54b423282db006912e648885c885bf0654183925c8483011ca4a8073051a4a3a065c05b01ee009c287852d0a560ce456085450caa149402388f30972065412080690bc650bc33285e102be032c250819d04d61bb49a9841305be02822f1c0f700b6009c296850f158212e40c6852b0a8a14942c483b5077a16b441f819d0dea24bc30982db88e602e416d424181ee016c013852d0a1e0ce4560852b0a8a23cc25c81950a4a2414a1785e30482233c250490581ee1494023807300be1b242e448f381ee14ac2968525008e009c02d8393122a233c47981952e9e536c49848f380e6057c02f86c90b921284a1748cf8caa19f430e840f081611d22e4c589076a16b443145458e862bd4bc4833f0a8a24c425c433981ee14b4013805b0b920ce40f085af11f237d4462cb5112222dfc2f543398b92016c013850f01ee14b419c8393009601c4034852b0a4a011c33288c502be058c0b088cf031a067449784730172103498048cf92a605d4a9682c51af623cc3388a2b068623bc915846719fa13ac37e8d00918b016c01380f70a5a19942e48d148ccb452c7b1912512a23f822e4c0f70a56009c45d8af504ba096c482805b004e143c07b852d0a562bd419c83930e8611b403880470b9253cc49382772f1205d42c9866504ce2b2c467833d08de05745cd466585760c240ae846f0cc90ce601380f700b6241c19c852d03c216bc0c988f91bea2d440574339867203dc01389070a5a143c023805b1226061c0ca8937118a0c2409a860f124d244e02d80270a1e03dc29683390096241c2958525008e244c495816302c20a343268625292a5ac41a18b9d0c3e24a4b7b84f30a1924ae02d802701ee0ce4483892b1a2a187a495c0f7004e241c489818d00b6143c29693291a2a249e8a98f63224a42b4822433981ee009c4838047124e16bc0c9833900e5249e02d802701ee14b4483852b0a4a011c4938187032a24ac49bc16313ee11e4b3f89f708f2037422d89af260124c6bb490e8925f10441b54927923a011c489892b02c60584146864d0c4a01cca4a96b10d920d0c493492b9a2a2452493cb8b12520e6c7a58923a0f6045c874491dac023a6248ac9d92295244e023819f004a01ca485c589076a16b440a49078a56011c45d874329622bd412e825b00e600940cf89058b5e18aa47cd14b1ec6449434c915891e3041451548e79eba13cc7ac48c79e7a4d6487448c58c1e187a409c0811e7a3d0c34c90e88d7f11b450f461fa296454c7b1915914d2048c1ef807e8c1f02f428692ef1b0d151611b83008a1b36ac6d486fd1b4d012e7098e991d723aec0258ebc89730c04a6d82668893020479e90f71e8643a401e97692b390dae06e8464867f1d0cbc494da84cf020479e90f71e8643a4025c03d2b39009e9e480f7008e012c47c8593004e099c13182650c364bcc7648e671c7e5de40ad81ff1229009e1f98061129a03dc02583d70a1a1624013833f0d761aa495192a90c3a00ac030804707ae058c25c8437081225641c58071034a16e40cf434f82c612f219fc04b07ae03dc1f98061129a009c2868163273d009e1f98061129a012c01386bb01ee143435486b5008e1d1cb824027804e17d4151c3a31459009e19f82a301ee012c47c83d70b12009c2e385bf079a018402383f307465644815953900ca4b7c25e84b703a2063c2ed85df1116043c0ae846914a20cd4534829b13660dac1a7807a86d707cc77e434f8e92469c0f98ff91f4e0d3c7cb402781ee14ac19f804b0a1a0fcc2c98061129a011c0ba95912e0a46fc344819503261d1c4be8667004d0cfe07b83f300c2253402583d70b12143495192cd091a122ca9285c711f20e14243807125be40ac3ce430ba9ae01ec08b90868547012c1eb86be8483) (q (ReplayFast.packedGroup 6 0x1e9c19e844f04a503766f48d9b0e16379a06cc04708c6060cb0b80d901ba139a231c047292a46f411d823d0e861ebc23b42cf8b1216fc1dc83f5038217bc4968aa710ad052e07b852d004e052c02d82cf0b5a1284332807102bd0b3e03783f5004e03dc2c4949f102a20fc375952508c601bc07b85250a5614b4013805b0b12158c2dd82cf0751158e07b806f07ea1624a4f8027102a1baca9287d1029650bc1de80f7004e115c1fa8589102a12e427387432baa1034034819c8297052c2d785ad01ee14b4013805b0cca21d4250c0f70a5614b4292806f07ea009c02d858907a2192c24888f10fa1118e0c986ff077a50ba0a5c0f700de0fd42c4949f004e20543759525107e052c06fc1d12c2e4f9495d8463013a037a0a5c05b004e03dc03783f50b12527c3e8852d029616ec1e882cf82be19920a5c3f50b12527c41f942f09721d0c0a584a083171bbc19a414b84ba02ba07ccf3d21ee43a49a7902280df01bc0c580f901ee0b3c013856300e2052a0c4cffb0d11052e2c485f50b7e0ed45c4892d0e3a527c1de804703c20d2c95d8689031224cc49784730172052a344c499034a07c40b788628ac703e403785890bea03dc167818b0b7e0ed45c4892d0e3a527c1de80470d12060cb0b80dd08ed03e607b82cf03c201bc2fa8589031616fc1da949f077a529c0239767125a03e436f96b50e6611ac32f866325760c6c26f80710931137eab6809525ca02d40ad816486375a2c9d640f980b6009c07b82cf03c201bc2fa8589031616fc1ea8813076a527c1de80f9008e0c6c2b181d10306063cb0b92bb0492137c10dc13d1456086a2b1c047292646f4209c29129290eb6134832706461ce20c5c06f01ee0b3c292852d0326062c209805b004e16ec0cd850f03c217d43448eff02c60eb42b186df0e3a549406888db2f2223ca2b1c72908da030c2b1975b01951a262fa87a906960d1407b84a1808e5252209c0f7008e009c02d8393123a0a761a2834b2929062e250806f0bea2fac16780f7031614b4287804703c2009c02d829d2d6a1ccc397846b0cc61b9c36f92bb2a4a1a24209888d01322a8c479ca2b0a3d1a26bab8414853b03dc167806f0bea2fac0c980470e5e1b9c14e44a181ee01bc2fa8beb059e064c023976709410b3e03785f5004e03dc2c485c1298255fca4f883f0d120b3c1de890b0dbe5494295834b09724aec576809903390b3e34480f700de17d42e094c1077a1624abf949f004e20fc48586df2a4a12e41678732897354b425c468981ee01bc2fa85c129820ef42c4957f293e009c41f890b0dbe549437f83490d11225620684728f7b116c06f46ff808e07440c387bd2c2d1a2607b804700de17d42c4957f293e170401394c112161b7c41f83bd0a1e5ec475f805b2a5e128444a818d046e4aec01a888d0a3e043c99a451f85da43d488d911d223e40bc44e947c85db3d747ac8f5b1de20bb478d44a187260a7614e8732877f02649b442cfaada0a4404c92bb03390a76331949480df03dc03792c700b6009c14e80f703c2204c2c4806f07ae12841678337008e058c1a79531078212342459787054e2024a92851f11ce0efc4a981d711e5147e25d83d72a62075c0a588f3292d128696388f8859f03dc03792c700de0f5c167953100b6009c47380f7053a0784b7284a1072640ac48344a1859e162402d80f7004e01bc14e86ff03c25b9447383d7067a0efc34485bf120a1784250851f091609ac2328476920f23cc03d89070e924514489cfd712964222482c689008e183c48e847908ee10bc23280d704be09ac02e848729290efe1eb81e10e8640ac48291bd09320e4c1df88f300f61d443d3820f24ce241e44e807e920b011c033818323721c44305863908ca035cbab84b6859f01bc07b92c7059d23ce2ad8f5d1de20edc78d455b822e047480242cf80b603dc013829d0dfe0784409833d059e156c4a742cf80de009c07b8743127e2b043a181e1127e365c6a58a3b059e23ccb908607025a0ada479c7430ca60784023858923722bd47fd849904ba096c03981f12d160efc0ff846b08da48046df85f28dff0784296852b033616bc0c988f911e603beb72833d01de367c56086ff1b4123ce47c8e5515ea097412d8c931b26233e0ff820b1a550a76037829d01ee0f5c2c485c70a5614941a783c110124aa214ec58900b6009c03783d701ee171c2968665053a21d446788f32dca0cf466e870919b523ce07b852b0a5a14941eb802700b604e44e084bd0816123447892a8919f0f5c2c485c70a561494a178653255212dc250846d120d0a762c4805b004e01bc1eb80f70b8e14b4332852b0a4a50bc14e88ce91e35c047098e9912a23ae2467c689129e195495484a0853b162402d802707ae03dc2e3852d0cca14ac292942f0ca652c4954815f09421512065d143223a22cc7ad406f853a032c417806e8e270e9c24c88f080df016c01380f703c2011c47c85c910261c4c0b18161119e0894193806f2f664974428422592a608942b187a501d6202c7908ef1028a3c6a467c7432f12181c31c8bf90186158ca4b471380b6009c07b81e111f2204c2e487131582233c2adce550bb60cf46c88d8f0ab63652467c743127d1c4e02d802701ee078447c85c910261c4c4a7480b824622cc8a147a59e96048c88e45639026158c07f889d29de) (ReplayFast.packedGroup 6 0x2e407b8339065217840388411017a135c1bd441180e2247430e8711081211e21bdcda71b061c1405e43298b26016c01380210b1220241e880d10c390c8e06c80b90b26016c0138021002a03dc2c4931d0b860ef402381cf04ce0c8c32086c70c2219cc2aa85e8864703dc06c818500b6009c2c98021002a073c02391e70b121af411f88631486185c1b5844b00e211d2133d31d0b12069c284886281b3086c06c4107867a336c3818cde81b303dc05c859300b6009c010801501b216cc0d08743008e068c284810711f2204c63c833d19ae157c6394107804e016c07b80b90b26008400a80d90b6616241bd864f0672068417d80470346142478b874302ca2a9c45085f307825b2408386710059036606c821b817220ba06cc0d90172009c07b805b0372078447c8813067a11446cd41b9808e162498e85c3257e4a441de8f1703e2218a06cc0b90b26016c0138021002a03dc3a189ff09323fec12e825b285a23e4102802701ee07fc2f5804703e102e62c9805b004e008400a85890b5602e41fa80d9036206e206cc0f70b26016c0138021002a011c2dc85890b5616dc292852b01720ea4015819f0e8614b452386648173009c06c81b101ee06542c9805b004200548f385ab0b7214b4292850f0172086c354826705ce0b3c194807106450ca656083290bd50c8e13d881285cf3a6439d8e1284cf0e4c48e82e6843716ac2dc852b0a5a1b1c13386730f12245205cc05b004e164c010801501ee0364296850f0d821aac02582cf0646086c88482c70171086e2c980210a1e14b40259525111a026405cc0b904350c8e2c9805b004e008400a80f701b21aac287852d0d82012c8f3852507260b9e23c812708ed0b3e2d58589285a03c41e2881480973a64b00804a81e31bfca9240d981ee009c2c9805b004200542dc85ab01b214b40788393054e23e43c2881284cf16ac2dc852d0a1e099c3c2861e854f16e4295852d0a4a143c2c980210d821aac47788cd0172012c10d812b26a62234a999109021609d4171952c8437147c16d88170a9a00f4ae1903a81e3009c2c9805b004200542d580d901e203dc013859300b6008400a80470b5603640c5c7a9015e0974a4a40f9923a5252078c269015d03664ff88bb04ba096ca16862a8173249c473806f223623dc8a1406f89ea13cc8a640218c363ad200ac58900de0fd405c80150bea1b940634015831620bc0108071017203dc07c85890316171c0f0806f0042009c02d866507ea03642df855902be14fc1e882a702c6058400a895309d21c4c49484672f660c8c05087a501e23bc47ad81f31a4d03c609189511fb1028679e906d023243da010c05b004e03dc2c4818b01f201bc05c85c703c20fd406c8b510b7e1564023933b0cca00840c1818f24ba230482f826b20ea17cc2aa86170c46058c033975712a6028449480f1018500862c4805b004e03e407b818b00de02e42e381e1267619941fa80d916a215640238073004201747fd853f1946058c4a9892908f203c620b820901e2231a104c93107361e920c5c0f70a5a03e405c806f07ea009c02d85890942199440480f70a561494013858902be052e1fa81cf0362230417385f30dde037207cc0f701f20ef402380b900de0fd4013818b0b6a0ee41fa80f71236188c10493e50295082678b81a12a8e05843e7418b8b122e242e097b303c249740c4414b8f9e585a07cc3bd01ee02e403780270a56242c2dd97890caa1bbc375952509720a3495d819d081a104423940f192a614343d2935909cd03665a897891ffe0a5430496572e9902e603780b90bea5cfa05cc0b900e2162403783f501ee052c06c85c7101202e40f0805b004e4cec332855901ee4f9499d81c7004e016c4fb816508be043cb0b907510ae0a9c0c581ed041a1e843cf87a70e961834403807b1eb203c47a540df9d323aec709934f1cad037606f861c81b3036407b80b900de0ee41fa891b0c4651ec22f96168173052c41780dd01ee052c02d80270b12036403782090ab2171c33281e102be14fc1fa815f07a20a9c07c806902be02e40ac88b502ca119c09e887329f902e61fa815f07a2124432588090172176c21584db2c820594239861d088604f205cc15f07ea086c24c823d1232059451584dd017211ca11ec0b50279086e02381f1199a48ca07cc3930e8611b4a7e821b01f1082601380f7008e052c06c85b525220ef495f81f12d1606843a18f1707ae0ee406e83930b1201bc1fa880900b6188c0ff82e70be60b3c104964308ae03e4a3c813d0cca257c2738c790ab65a62104c1a11e2e011c104861d0bda08f43e78274859f4a4495f872324623a4a06ec0f7004e052c2c480d92676037403783f51012016c12281e10b6a19942ac815f07a20a9c037815f0a7e03dc99d80d90296009c23186ef02b20cd4307923719310916023929100e503763a191bc81b303dc0a585c10b1216fc1eb83d507720ef403783f5293e0b3c37780d900e2016c01380f70b12052c2df83d50b82199403783f5293e0ef41dc83d7059e1bbc06c8393008e06243a180691266037422b889481bb01bc07b85c103c216242df83d707aa009c02d8e5515b20374273854b048a191c22780f88a971bac37783f50b12527c01380f700b618742a593e701f2112c227c44f2baa19a403d44e79eb213d47ad444f8ea2)))) (q (q (ReplayFast.packedGroup 6 0x3867ac911b10a64222068c39b223a3f2483d8f4b29aa209c3ab40cda28a447c4598f5c816b016c01385930042005434380190d6a03dc2fa802b0d6e011c4098653016a0594066802300d23fec209956d02a6030420b80d102663c8406582090d5903466078b9317d903362c480f7003217d401580b50b26016c0138021002a1abc0b2813f0d6a1adc023881303721a8c039839308da11ac066808f093255b426f92e5065e0f6c06880df8f4a202c06580dd82363c6a068c2ed019622dc03f9088819b194c06080d12ada037a05ac0f7003217d402d80270b26008400a86b7021e057405a80cd00be01740348ffb191e55b405d855508e2185c23240cd80b6009c2c98021002a006435a858901ee17d402381b90e2a194c35186af00e60e4c236846b019a034205ac499016a55b2068c01f06360f0434440cd80ea249417691451166447a05cc13d14562f445e082bd17c101ae04c8433033a0312016c5250cae15540f8952501322222015c027005606c407b8589003217d4337859300b6008400a852d0a1e1a8c35a804b005a073c03583c501e21b9c398406b8b12218a016c6a32a4a061c2c485f50cde011c38a8815078a019c0388197125e1034238402b8b12009c00c85f50cde164c02d8021002a03dc296850f0d461adc35a804b2a4a00ac1c9802d01721b9c06683c10bce17944188069241201ac13a845b110e11cc21988f280d700ac02d80270b26008400a80190d6a03dc29685890bea19bc28786b70d46012ca92802d019a01a41e283930a4a0a6411d806b033903362dc80d11342169205cc0190bea1cc2035c10d11e500b62db80470b7217d42c4871508da11ac3318815078210549ae802f098100ae02d80270b26008400c80f70bea011c01580af04d2062a015c05b004e164c0108015003217d42dc8ce50b26016c0138021002a006407b852d0bea011c2dc866301f209a448887c0803303dc216859300b6009c0108015005a1b0405c80f700d614fc00c802b01c214fc01483f50b26016c0138021002a1aa407b85890a4a16aca4f87c280d7164c02d80270042005401686c10d5202e407b975d019a01ac2d980dd05260d34136807101ee009c2c9805b004200542d980dd008e1aa40da8589020e1774b20814b8e8e11e2083c59300b6009c010801501ee0f1c42f895881bb068495f895902c64dda035c59300b6009c0108015005a1b0405c83d701ee0334354975d036a16242e1969d008e031c1e280dd1182063c0c1925d0bd609ac1928a432d46185c232847700d6380446140dd808e06d442881d712b103362c9805b004e008400a802d0d5202e4bae86c10b56231205ec7a9015e2fbca92825d02de0efc066402d8172164c02d80270042005407b802d07ea011c05e8107039e068c2d9814b05de0f1c32a80dc829716ccbaa905f0ee62a7c1e340dd808e1af435582ef0686085406e4107817a011c1fa81070b6616c40c84107808e16245c481b92f66041c06fc02b034902f602383f50b12149429585b90b56205405e949f0dd600ac0f482ef0296067a05ec5890a4a14ac2d585b7075100b62c9805b004e008400a80f70172011c05e802d039e068c2d981b500e20ce406f85c919fa33dc2b38ce281bf016c07b80270b26008400a80b9017a00b402381cf034616cc0da86bd0d560bbc1a186d9034e00bc0b8841101be058403381cf052648acb3b961683470a4c0d181e12eaa497419383230bd5068e2c48267263a0bbc5c4834c805b02f407b805b004e164c01080150172011c47c821b0b66068c0d0850905de1724016421b808e06d40dc81e116a22b6442885550c222a7a05ec05b01ee009c2c98021002a02e428785ab075a012c05e8293059e1aac1a640bd8b26016c0138021002a16ac05c83ad285a143c02585b901ee09041c985ab0b7206d415387890c3d02e610d80bd0b26016c0138021002a02e429f82050cc9062656c88510a12068c0f0869c817303dc02380bd0172164c02d8027004200540c485b30b620644038859300b6009c010801501ee02e405e8047031216cc2d8819123ce1994198820506510cc61fa858910110ca62d880f70b26016c0138021008e16cc0c885b107ea124c2d980f7008e164c02d802700424f940b284790d4a4c320c8c3f50b1206840d18641101200ac0b884930c41062605e83f50b26016c0138021002a03dc2c48189039e06440f088630647290c30486110d8d064605c8189017a03dc2c4941d07ea527c02d80270b2600841fa93e50f9e215cb0b418981ee164c02d80270042005405c80bd07ea011c0dc866502be041e0f085890d3a062206ccf43010221f487b40bd843603dc2c9805b004e008400a80d9017a16cc8f388f9148e06440c1806700e2121c4978476817b016c01380b9017a164c010801501b2479c47c83d70b12170c07b859300b6009c01080150d82204c1988107067a19542f085db130a590495140bd8b26016c0138021002a036405c80f7017a07842d988f91026479c19e8d9b1b3a159c0388d84817b164c02d80270042005406c91e7017202f447c8813067a336c66a856700e2333a05ec59300b6009c0108015017a03dc06c8185047e1af402391e701720ce410282df80ce01c416f40bd81ee0c8c02380b9034e05c4015859300b6009c01080150d561af42d880d923ce) (q (ReplayFast.packedGroup 6 0x9ac0eb42198102007440942158302085419e8866842b164c040812f102506760c087430b26143c2dd85a70a56064c10c8af502be096c1e888bf127d02ee093804b033a00542e0852b0a5a085437b932506661bc4135825b0c26119410d824b02ca02ec23942198432112210dc59329b6178c10cc12f01010856093804b033a17042968df5041300542c988f9025e067e8b98feb1eda5acc897419d802a17042958af504b61bdca588743058a14b42878593008e067c012807308da03140ce80ef0a89068e19f8a692dca1512093c04b024e082404e8b51002a4cf403081a32c920cdc0b182b1070a071c149925d00e209aca9c838b230e141c30b86090b7e52441dc841708960eac0f888e110fd08260c880150096049cabf85c116a24c8425541f192a624a4b7b84f31195068ebc4852b0345049e0258015024e080c0f88385039e07440c7809d002a06e4023933d00c2164c0389539230e141c30b86090c2216fc37883bd090e222cb82844b016e4f1c15b865c83e3064409341d78c7648020dcc191034702741c291b9074618248c395388323011c0c9959083171bdc378825b0c0e2bd20c0c6bf267502761da94ac809707848518181013a062c0f085c10a5a143c2c9804b025e3a7470d93751c8102760f085c10a4a0274ab381390e6e462a04ec18103c21704296850f03220d0c04e9617012a068c47c801d1205025604a82c6834706441a181e103020274b0b80150406011c2e081870492065429597890a5a0d0c00a96490b82058c18382b90c264c040dc409d83220d1c0f0818106864aec00a96490b8214acbc491db0a5a143c8518593034605840b18203241209d404e9533260206740dcc0150b2641c400f86711b8604bc2688fe303f245920c8c1e103021704295852d0a1e00540c891b9032a0c0418493bd026a37d42c9819c832307840c080150b8214ac296850f0b260644135825b15ea068c0ce8df50de2184c232930108e506760ce88f8834704d4214419183c206042e0852d0a1e00542c986f7032237d44668927033b04bc481419183c2011c2e0852b0a5a143c15d81750b262bd414888cd04ee55741848025021e04ac0398a83072611b428f812f120611bc118418b87ae1efa0c0c1e1024f1704292957f002a0e148c384aa813b02743de401f85b6007c2a6903c80df01bc8a184f12289046e193942c821b1a044b440eb825203aa07cc01b125d03de32a890c81e3196409340e787ba2272070c3d70c79037e3d980e6817f0e9405f40dd8a4a11fa06bc3eb2f3d03461eb92a2819b0a0c12b40cb8ca246ea05ec27d043102e600a9582813f017c2d0406b82462ffa013c271004d016e44e908c805b4534845894b1fb100ae79e8fbd1e864abc836402784da07fc13c401f85b604642a690048033028409180dc802b03dc21680f700b6009c00c85f50b26008400a801f036a00ac2c480470e3200b406388c1078a0fd498e85eb0306290c30b836b00e211da016c0f7008e016c0138589003217d42c98021002a007c38c81b50d6e1ad4428969d018e25640b1816107ea071446b80df102500ae00c859300b6009c0108015003e1c6435185f501ee16241d68815078a00ac2878593004203c474c960105cd00ae02d80f7004e164c0108015003217d435a86b70d46007c0da85890cde1c6440a83c50782011c2dc850f0d5e012c2c980212a4a02f40348163005a01ac46d8780803f00642fa96bb003e03dc0e8859300b6009c010809f0e621b9c95d96170056011c03880b58d9611dc6e380d703e1027e07b859300b6009c010801500321adc00f842d0e2a196c32981cf008e071c2c485f50d461ad404f83f50e8a22c445c892d0bd207b42358469030214f428489c9092a24f405a80b90186043c07c80cb2cca3c6a065c07b0ea21cfc2b940b98f3a28acbab805101c102d649880d1000202d47ac96ad211102d61cd907b2d5a3d2a04fc05b01ee009c2c98021003217d400a86b70056007c0e786af085a1c5402386b5102602d406680cb021a099c04f96f90d0e02e420b8071020102e63568f59223624a496b409f808e01c4033809f240602e204fc18300ea027c24340b580b6009c2c98021002a006407b85f50056007c21680cd0e2a011c05a810d8b12063c0c285c3263a0ef4496877f065e185c1b58c2a816b03dc013859300b6008400a80190056007c21685f50d6e073c40986b5016a0e4c0668715008e099cb7c9203020211a408d82c100ce043208dc209026504360ae80b7124a121a080c4712a561c9c06240b58d5e0e4c21681cf008e17d435b86b52ada099c0c180b500ea027c0338486813f01d4497809f089611c205ad203027a28ac160401f805602d4417801e816b00642fa80b52c39007e2c9805b004e008400a80f7003217d401581b90b7a011c2c480b50d6e1ad4409949315b20334428850900d21cc42f280cb003e0484091811b1e0e0b5c78d401fa9260e4c46b810d00ea0f44080801e821b08f4176801f00f61d2455d84ef122502d607b802b008e164c02d80270042005400c87150b1217d435b86b5037216f421680b507ea15643a281c10bd207b4458850908d611a40d2862500e655b402880c1021e038606880f901c2041c3a487ff00f63bc45e98f4a820f1d54a6a96a71f3d03e679e80812ea23ef2068c93101a2) (ReplayFast.packedGroup 6 0x39120dacf332d663eca0c8d0e11ef245dc3a08ff680870644021818083231bec2c9861b009606040c88351036a3ec42c2843a836b1bec2c9861b009606040c883df09e607e42008807109a51da0d0c3a301ad064600a8043032106767328efa83230f7c2798f3721b600f4a91801d2b7240748648119278e41a20c0c6fb0b26186c02580150176547420088010e9606047a894292171060605d80150df6164c30d804b030254742008807109a00543da947683033d547e991350e8242f20b3d5110de22864aa5415f8b0a07f474580f3909e174a077c4f5115d037605f9788813b4594210904c80c73fe42778ff28097012c04e86bb0d520f5c03180472582057c1d195912e0a59548f384b3085e1874a92937b08ee59041c386cb07a10276031804b01ba03cc04e80dd01de005410197350412067c9e383a326a211e448b8417261a255c3088d33230e212a0a5cce51a0a159c68640ef814605d429685b904124d44686819504fe32ea04ec04701de0272079c04b00c603cc91180dd085a082459983a308f103ce025806301ba1af4216815f074603ca06ec04723ce0604ac8820881a3376c63584d31b9d02de5d48cbb05863322031c06301a202dc038885e816f018c0688137008e10dc02586bb0d821aa400a80b716a21e8c9bd95250c3a590402395910aad02de031816700961aec8dc8743016d034602580630d821aa400a8a1901a20374038806701e25a740b181610f464974af28afb04d6011c0a596752d150376031804b0d761b0435483d7008e00540c8816316a21e8c4ac853b01ba4aa41ad419180c603440b3c01500962864078c8e50f0e1c3c3838df281a3012c360956d23ce02de02586530d76011c00a89ff04ba0814ac8853b07ee037495480d10b4a16a43d54063809600540318163016e06d407780f100e24cec301969d1432184433b918702ce06744b181899bae15846ea40f1802a28640da8afb036a00549a883f703720e9c34e823b032103be0b186ab047e1b6446680c30a4a01c40788476816f018c02580b7244606d40c48071267603ba0c4c1b5002a286457d80472b22062205bc06300961af41a389ff016e01c499d80f388f219ac23b40b783c2018c025895903420d1c4ff81de80c7012c00a8a1900c6011c04e80f32e6a075c0e7807100ce1484901820511ca1e2423c96e512c6049424380b712520b020ebc01501e60814023935103130fdc0c481b98b6e13940f440f38c6a1b1c10286770c6a00548f3935107ee075a04ec13503c21aac07986d880c7012c0dc842d00c6488c04e807101df2ccc23c409d802a0274102804701dd027600a8a190b721e22031c015009628640dc82050406011c0f086bd0d5623bc0f881cf00e2019c10a8649283a018c8f18dc680c7018c04e421580e2073c21680470a4a4c840c382df2daa1964adb41f183c200540dc80472b225cdc56c81df808e078400a95912e6e10b402581df07262fba0efc04703c20054b9b8a19054e0074037902d1bde3f920dcc04b0c6a011c00a91e72b2208141fb81b90d8e19dc0ebc4e50b4a16f43d541b98e860054023804b23ce27fc12e853b01ba060431a959107ee081412d825f0ca6286434381e10d561c8caae861d0a1e16940128497081e11ec039815b0726059467d810f0e3d03beac883f703110276077809d07161e74b4541a58c6a1eaa084c12b0211068e41b8f66833b36d46dc87031b4906460d08ad90c82077a0b3c16102c60424494935a81e708fcb8d8d7b01865be415c840d04da5492077d53301de0b8c08581090046054c4a6827481df513417f894d2c99018e17d82e902ba513419a894d013a09d40b880630036069a075d16509e245aa05dc4f509e644c204ec553129a56dc1c8406fa29203ac896404b80de0f5c0258015013a14b499d8a1f030210d422285bf07264deca8887a31bea39347168ed91dca0f8c72e409d80de0f5c025809d0f460d3c1eb83cb091a122ca9285be813b03cc0af80bb01e6012c534806f07ae01840778191013a16fc4a6858d0b160e8c0a540ef87ae170485185c50a4a14ac2c680ee817703cc05d815f91f20074093cf6d1fd64dd489740f380de00540798df51192195437886130c0e184429c83f707ae00546fa91a32a2206442df40f380de0f5c02580150ca602ec1fb80f3282e194c1eb85250a56064c2d392a902be0f42079c01503160f5c2e085c50a5603cc0d140bb802a01bc0dc83d72afe170485185c50a4a14ac1e7858d017503ce2c682b30d0209b444b40efa05654c425b86810e8e536c130824a8177194c3a191b90a720b143a3935e80df02ec093804b00dd03ae7b593751fd101be00a964902c2058c0b3806f0a5a0f5499d85bf072601c41e580ef01e607c2037c0152c920ac4104895303e203ac07f801d00de08920b3c047002a592414a87432f1206041a6860b0a5618e4104826b0642119423880710432069438981671706525c4b1930322d503be30f801d22e640b47f540bb8176049c00a80ef0dee5444378826904b6181c33e855715ea067429687ca833b00541fb820911920f442dd8ad900e2371a077c127002a03bc6fa82090a5a0f5499d85bf00e2162c2a88ad881df02ec0238015024e0fdc02586530e86060410480ef033a08540c181d1039e46e4038860b0c720864238893f08ca))) (q (ReplayFast.packedGroup 6 0x79c02483a5032601cc028852703aa143c96084412caa0b0406781970aee17340d9c2c31ec9065e0c9807300be0b12067c3db07ee0acc0cb80cf151e385a067c431019e4c520cbca8f1ed9033e1a486a7070502d60ca8431074a012406781e51a0a339405a856b0aba31ec0cb8d0a835715ac2ae8c7b1486342a0cbd3551d5902d6234846500ba02d2067c0e9032a033c97c40e983ca2682067c5010a0a110421883a500920d741b58477297a07946798ce5167232ec68580cf04fa0de4074839d0fde1db20cac3a50092062c1b78ab7076a0ef40ca806125e6564491a838907164e9422c8197033612fc0c9821f0a5e05743768cfb185e133c688419b874a0a1c5884197874a01241b783b500c20e2c22c9591156e48d49d281c707120ef4979850f07760ee40cd8197043e14bc3ce86ed055e17bc34281ed0d0e06cc106419b874a0a1c23c4195956e0e9402482b90356149c0ea8101032a066c40741ab874a01241b783bd162211c408080f90356030215ccab7074a01241b783bb077a0ed4960818b0572149c0ea847101f2027c23880f9058a33943e08067032d0b16287819300e6218c02887f705820acc54782c38d363bca159c2b31ec90b061588f0885732adc1d2804906de0ef42388479017e14cc30b850506d50ade28b94cc84ef0e2430e82770e550ace90d8fe2856309e47c6417f823a05fa14ad7471e5d003e00791c0850f012450e8373076a4b3c91a405b80b6486a13fcf6d1fd609e61f6921a84ef489c13b41bb837601ca13bc6e30e6103e601780f884d359a43c7850f09d9062e134818b04ee3ddc13c913884ef09a40c582772f2a0a9c7e742698092062c00e826922aa3ddc7fa9591038e07cc106876f0f4200049ab426980920074143829504d256440e3857f03e6083413f876e854f0f8c90d4299824615c214ad2c1074a3bdc7fc8fdb1fda01842bf88211e8618dc1a48f910072047c7258e7d0a1e1a1c96a951b05271ccc1da91be850f012414382692b22079455581f319550a1e77b81b91f6509fe00596bd0f4104ee29780610c864b7c09d80610f3a065c9db4279873600f4b5c8ff484ef3d441868ef684d30f8c00e826884e359a43c9817a84db071cac8426b81ce486c7ed4269a4363d72133c57903f20fbc2cb867b0abe1742130c2031a55095e3a8874f15ca473c2cd418ba2da062c8948fe522d214547658ec91ece1cec2cb91a107260e5c8b58687228a0184151806525be118491342418f361e9c2bf81e903e659ec8f9418ba582062a10dc1b9219d062e10d818a8477080c65542338ebe388a10dd1691ece3f941f7921a8317062c10d9168846307ac682421b8d0e3d9c7f281e98afe48340f9962b1cf9062e8b5818b22da07a48b091691e86086634a924083d345a41a48f671d9207a47f289ef228907a61d08a2c8373145c0bec1cb007605f20c5d16922c244a428a8fe52f0207cc2bf81c714f64a241cb904926a245120c0c4a3128903ce0e5817c81d703ac960804281d7005406880eb0da60fac0f484f10df6005402183d503021bec00a81b903c203ca075c01501a24594075847d03163dac343801501d6459402183d523a633ec82685b91565062e00a818b008508568f380a881a3010c9608015008613cc06886fb143207a436886d30436164c30d804b0d0e0f7c10c82148437164c30d86ab0436194c112c89b277220ba10dc2bb1bae03c417a82ef05ba05846028d5b1aee31ac5b480a504fa189c119418b8df607a40c586cf01ba232a068c4f3008600541ea86fb1bb207a40c586fd0d9e05846eb80d10bb25e24235852906d907a637d81e883171bec0c54219803a1004400874b00f24ffc01d901d272a43220c5c18b0c65085600e8f731e8e3d8438b8121272a3c42104c1f5080a4942100c3e129dd07f61cd8da481af201c3ff884d0ff2035a0f4cddb2c9228640c5c18b1ca906e6040833d03ea06e4ac281e881e703cc86641f181e642d20f4cda116a207d41008d3683bf046483e41d9ab96121484a415faaae3cb2021c04302be3d9c021815f002a45ac7f296b3225106e669b96491a39057e02181b90da60fac0af81d901e707d42c280f32aad076637d81d91c7e012c7d741d983b25acc79741d980965acc70b415f83720fac36980430df6164c44f8fcb0096057c85a41b980861bec00a8ed3225a3fa47b5804b007a0fb486994290e921d540dc81df010250a43a487550ea21e6c0b581f32d5a0764045854f2135077e1f6803d002a07cc468906f0aee0df484d41b9802a44b4a1487490eaa1d443cd916501d611f4a43904d07da05ac0f981d920de022c14d8547213506763d396348303468c68840438df6164c30d804b0302010c7a88ef72eca3cca021c6fb0b26186c0258043030200540ce81b92ec23eca0dcc3e10df600540fc81b9285239943a887a71c0e083cb72870d0d82080c69a41b9ad6642e20dad24f29ad067689d90e12eca3fda0c0c6fb0b26186c025801509e60f7c0c08615033906861018bb8833b005437d85930c36012c0c083df09e6067477581f90802007440387ff1e5a21343fc81a0833b0f7c2798427080106061ef84f30302067427993852eca3d520c0cf37217a3edc01e92d080871bec2c9861b009600540c0804303220f840da81b91dee075e7f684f51cc906e6b598f6f050e) (q (ReplayFast.packedGroup 6 0x4474277847d2a42548c7328ba10136200481790b3006e43a43a5823f2df201ec08c907a833701b40c580cd2f2a0d4400e8f5b09de066a167c21f1de508ce11991888213567c8a140cd819a0424036804f0746097e29a8515073636b2066c25f0212033477a828f808e56440e385152f010336084806d03165484403873f0f4e2004503804707be0e8cac881c7042614541cd82e12cd22d74066857484bf0424bca806c821301b40c5804f04be3d3ca9087ff02123bba12fc06d0316013c1ef800724363f32062c3f300ca4b7c8f481d304be0a3c14b80c501325242036c04f031601b4b4382c58a2a0d447b2847d1de60fb496c42c388fa535c3a791cf0e920d4415496db05620ae608f90ad08424bf2154c515102101b60368f4c84e709e47a641bdac2e5642036c2791f95013e960818b009e01b40de8273050f00748a78f5f080e431a139c17507be00748a78f5f09de11f41398400837b4b040de42778e624c9c1998164837b013c0368ecd031606f47b895210ffe1d542778ef907420124ac88b6904ee005c3ba8f23278e3c3c090887d082e02b4a8d95751ab509de7bf8b691c4e0aec1a480cf1b263df445193ce837b0f7c143917d1fde06f420088010ffe1d2c3cb87551f8506f67f780492b22071c15481bd22f63d241d790d9021e12fcb8441bd874201841f992df0a9209dc91a845908c20d2c3319491037a28b2154c0492b22071c7f78edf07420d24067917b1e92436431b9053007201e4149c8a50ea1033e03092df0a921164067428788fa13bc1ef84011cca09cea9188010ffe1d2c3fc9559002e09cc872863720b909ce1a48d9316d2228c071828309b248943ea943c83ab1cd486c419b803a15fcae787c71fb104ee50e91f10742009c09d41898312369207bc1f308a5001e1ef84ef08fa54845d08801000e47ea074c01d0a6d01b60c5804f01d201b4960801d1eb65c6477840e9833603a40f28cfa81d30124ac892c1074201b41ef84ef1c3e3dd4074825b06964d54331845908f21ccc39893270a9203da0cdc06d03360d740ea95cf103107561ef81d483370124ac881d125820f7c2778f7501d30d7440c92c11c3e0124ac881c704ee3dcc2bc85cf03f2003410693fd0f42131c3fa406d87be01b407492c1003a0f7c277921b1fb103a61ef80e900db10045d08801000e00e43a5806d00f502f667d8b690326063c6e88d5b0c6202f2074c3df09de0a4c27792c107be06540748272832b11040cd40e9874a140c02480e925e613bcac881c725820f7c12487510f4e083410981ed066e0a1c03083a507e6152496f8277032a28b2149c0492b224b040e781d105520a4c97b8b1108820ed405f8ab7246a46e413b932085274b0413992c105260aa690d8e4285270124ac881d1038e09dc143d21b00c24b047c78ff127fe00e42bc87511cfa2b943d386872746084c287833723e20a4c55b4277874a595403092c107e6152496f88ab08b20d1437380cf145a49b40f386751a220cbc2678c2e84e7486c7f9426983ce33ea124d42927fe405a0eac47d2a422af48d5405d827a28ac937404f80ba013c0ea4245a28e08de86882731fcd07567b481ab21a106f607b87308357072ca1487510f4e069eaa28fe6832b198c2f7845901ee11e2027c05d009e4b048b1404f80ba062c7b4804f228e060e7f38171a65e052e091811f0232005c82595e72131013e7b4806107423f9c027904b276e071c0e78521213204644a5879f2a89013e7f3804f25ce1d44ac887a72051042623e857f0d360034b6d40cf8d4e28b205ac3ed056502ce09182688137048ca938250811f1ae4490405d874a01240ca843f0882595402e80612b22023c30c809b039e0744293817123e20ed41de83b907161cacb45879d0162079c12581a68163054c1548108813701740478061032a0e9404d91f1076a46fc0f2814a81370e9428096d508d207946728d0b0ac23432047c04900ba56440308377074a062c0ca8441086210fc1ae808f23e20ed490f9235237e06f404d81bb03ca32ec6828ce516723434318839d2e862eda04dc061071611840e8827704fd023e1bb83a52caa1104218804906ba0da497c9575032632ec4d08ce525e60e7409d87f1274a2194b6a950508d2343202ec3a5019e4b541dd83bd016a062c9608195082e1104218843f009201741228d0503a2026c0b89641034e0dac125808f08ed026e0d58ce480bb0e9406792d507760ef405a92c10316065420b8441086210fc02481830c3205c4b20836b08ee079cb2a808f00e646f402f805d0e8608dc17582f90aae5d9c13a408f8582196c1dd83bd076a05d48dc91e303a2019c14380390692071c15d853d006a023c04d93ff02ca1d443a6810f0f4e1cfc3b1820d042615bc05980b1061e0a0c28989b88307033c05a818b032a079c1d2819725aa0eec1de83b5191e0e940cb9655086210fc024818f039e060c431836b0fee11dc8dc834903aa385c90d8e3e83ab07440e3844105820aec9608431087e105c02493150d4e1cbc371921d2c2e4aec1818249006a043c04781d5050f3bcc7ac821f80ae06ca0eac03927fe1d443a687a70ec6083410980b103ea228c97041978d92290c91c40cf816a149c0ea83a5031606542188049019e339467d89a31342143c3e0818706d633cc26284c925b1033e05a81950316) (ReplayFast.packedGroup 6 0xb2416ecf4d223641f406d8fca859324a404082c91de63f8c7d086db1fd10b260db95df1ed640b47ac41b7a8ca1d243aa894b2112462484d41298252041432c86551c363b1477f86b70102048c1838eca820b23649da93a7012e0114b7c8075002a04140b08151264e0a4423692bb04ea01cc0db8034820b4ed404b8129020a21c4b5088be83170184285404d873e04d495a804d0c6e110472d83b506e611e401192cf23d1023ea69818b011d0af609a82a3874a110472d8a1301f211c2007c00f116d0a2e09f96a0831746fc027c3b50782562a01bd65129ad009e23e84ef0135006e0c5804f006e006c013913f05163d4c15190830d723f4479f902b20690a8e04794d308d21ae41a49531076a44ac00e912100c20b241c58fd1027e2182145c0171ea60a2c841811700f61d244a58fd08517005c7a9812d03ce2ea408e81312069093e874811d205d07264268266817b53fc1238b84804f02f4127818b0392006c01b804f004e00741ef828b1dde3c64242814501990a2e09c8047021a580cac881c705161e843cf874b0f2e1d54042807b20064b147c4428b874659540308213041a0cdc3da83f325be152422c832c804f02f412781c90316006c01b804f18ea007402383df004e3d5c70583211e95009eaf39713091e04e4a998c75004e4ffc90d8f88804f007408680470ea21d2c3d3880107fe0e4c01387b52689009e02380270477585c88b410da4363f2205ec04f0036072412780370316007405e828b03ce268403080470746564459c823b07e6152496f810d08b2332415184a90f3a2ea401a815d02c606146178cd919760af445142a3acaa04dc194856885173d2c0b7cfc921d2029c83d40bd808e31d4096848f2a66079c05e8c2f02a6058466c823b004e585c63d820b19562a9c12e805f02de54b478b828b2cb508ee3da823a849f072400d8037009e062c12782dd05fe0a8a16ec24f05ba0bd418782a39faa3d5c15190be861f1ae41a4808f03ca569c81594bc849f093c7958517019d093e0f5824f19f6268c1ef830f00f62ea43a4815d185e131c971430f8d2e12a2127c1eb025a02f45d48c2f02c2093c53481310f89093e0f58cd9049e42a47dd82a380765dea127c12d175204c412741c98036013c7e5818b07da013c00d921b1e99029ea7b874924a9006e19f801b0316029c1ef94ef1df1029e0c5803700360cfc766834d07be029ca778f7e814f0f7c174804707465644b2a81d1056e0a8c1a2839b29d61ffc3aa8087279e014c7148ee316ba317c0e4815d02c258645f68d851a42029c141830f01c607dc8d8434587be04fc0a285691e46402ca75854d29010a8e1d1965500c2152496f88ab08b20d14151434d8036062c19f834c869f0074b1e90c685472f14151434d87be58f4a778f34869700741cd8f5f26fe431a19fc01b03160f7c33f4339867200747784339808e0e8cac8851507365894672433187360722196c165065323d413188e3065d0c9e815868705c10c96096920702ca50c43124323825a481cb5181652e5a1892190c2b72b210c6eb118f06860f30145fe84cb183903b6815843d01d90bfe09c86b906921cbc17dc1e524220c1217ac1e5185d0b760f280bc859304b40b2424f859a0b246878cbb0d62093a05ec13f2d4602f45608d11099e33ea05ec13f2d46481c0968c7500ea33ec26684cf19e6344407c832d264a05941d1834b1155006e0c580bd22e200dc7f38f69007a006c168d099028a0fb403c946f0e921e6c3aa92c51295006e096848f2a663da47f383ed1d9e3b3400d82d1027e054cb0b804708aa015cac8914685a304b4168801706920592168d4e920960474b51829b008e04b401e8ecf1d9a0adc0b29591066e3f1c1688c0b26b1006e7b48fe707da4344a1487510e921e443aa801b027e26f4043401ba1a204b403a8f6929d2481c82596a1003602040f5811d29fe2dcc123959101f109fe8e2903a83c7078c75a4231abbe4fc205ec18b04fe02f428a8ef3007a57fc03c40cf8a6a08c205ec0bd006e013c14780ce856f073c096848f2a66585c913815302c9033e28a85351a0a07aca6986b9299e0d2420b8eff128a3cbc15b883d00e215e40678f6a817b02f47798269ad1a3f5a05ec04f006e0b74023818b05ea09a409c94d30d72533c1a4808f180a3bfc6c9872f2d6a05943318333017a525217ac49d09fa20b4415896d05ea0bec7ac886d1e12145402083650fb61d543f3838127b10bee01e80790ea21d3457287df0a2a567c8ea89451d663adc81d857d0af6109217ac0a3026e5984815843d01c6284c07c847316c61c542658b7085bb145429a8d0503d6534c20b894510da3cbc15b80711b5900de027818b006e0b7417a426183f2098217ad12b1fa20074890913309de0f7c7a984012a461ffc81a9707278e420a16ec03705ba3fbc8b183e329de3dc2171c3df29d9000600091c685bb062c16e83df006e0b8c17442edaab2228a174c01d05cf53bc7af42e387460b7e27781fc85bb00dc7f38f69007a0b749ba8079228e1d443d380472052564216ec0371ed2062c7f390d128521d24b8390992d664dd48b7914705b701849bf851b072642b40328521209501b623c806d08ed066e28b92d8819b4bac0f98757011501b6204836a806f01b4066804f0316066c01b82d7803a3d2a01bc3df003a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee426781f92d8d05ce047801b02e63d5c7bd8f6d1c563dd41cd919110021f74b0d804b1e7105ce04780190746006c0bb80150b2605ca0bbc01522e63b5c7f5804b03f2483c86a41738c36012c0b99137227a101c85f417382de05cc1f0963d21c505ce0fe8d0709de43720b7cffd2eca439a047c0190036023c2c9816f0c360e8c00a817707ae1ad40b9885f0c8a54c413b841703e23d547a88f051dde12a498c8f1883e30054681850f0736391c1b0417782de00540bb8f4f1eaa3d4416b8eee82ef0e8c0bb81f11a0609347b783151e1909361d1839b03fa13bc1268ef485af13bc13041f187464f1c0f88f4f1eaa3d4478c8a5b1ddd07c6681817703e23bdc1cd824d83f210e20f8c1fd29d613bc3ff8ef51e3e1d5481241779ef20b7c7b9408f803600640b78061002a05dc15d83490d6e023c399872f0cbe198c992812f049a080c08781f10f6a2cf468e815d114630e20f8d4650e9a1d2c3ef880103e24fe48bb905907364cc20f8d4650e960b8a0bbc01b003205bc2c9861b074600540f8849d07ae1ad442f86452a62143c13b8417128a5474254807b0ea21d243a587a70eaa20041449517284e0b5c0bb8ea71d46420427c81f9238e4f3c0a0882d041e556c02a83110f6d0b5e03d87510f360b5c7ce944b1f750b5e03d87490eaa1d4442681f9279e0ebc26785650ba90a267e9913b206e3cfc84242778d6a0f5c1d19655096e11e41e083cd0916197ca9c85010a7107c600d801902de00641d18061003600540f8828905920b5c13b8fcf03f2483c1d790b9038e5e5a16bc2d7193a43b216bc1232d5509de13b8fcd03f20ebc90781c72f2e42da164d51d227640dca3e913485134d449e381c7043a0ad414483af1f9d0ad615a90ed022e41fa15ac12314050a2613b83af1f9909de277952116d23014400816302ba1d2c6c982ed18d50876a8e8fd3210a44ec89a907710a907c600a81f104021a648bb905907364d3a0f8d3c7036f080401e907700ee1d2c400974b17a63fda0b7c061002a05bc7b38f4d1ed60fac1a881b706921adc047872f1eca1b3c23e85852cc60ab20dbcf6b074602040d483d70d6a217ca988f091e3a3bcc048811325d106a67b280811ed60fac77981f903523c241bf8f2f008e56440e393b12ea506a69a893c7038e3c740a293fc82df00540b7912d22520fac0d483490d6e1cbc36781f1040607d40f08caa83530e8c0d483d70d6a217ca98903120fa3cfc7e541a9810244b41d18061224e048c7e581f9075e071c0398047043905be1d1801502de0f5c35a817310be54c40408111007a01f43a8879b0e9200540d496b328963e820d4cfe9213653dc8b5416f8746018400a80d306921adc399872f0cbe198c3679325025e0934087812b007a01dc3a88749109a056c43582ac82b73fa484d91652e0e45aa097c34926a254bc09a93c703a629c40b240d38102034c07f803d00fa1d343ef87510f4e0054097815b2d663f8a0adc03d06a25accb708fe4825f3fa48b2904d266242b42b5954481a7020401e801526a24f1c0e380790ea21d243d380d303ea0832069cfe9213645943ba916a80330064069801d11f10066069801b002a1fdc00c812f02e6056c16b801d223e4474a3e902e82b754bc00e911f1e96447420390b2825f006c06980190d6e0d2439986630cbe0054397932502e61fdc097824d021e04aca7895df003a3c1c7ad8f5d103e3c6a097d52f020b0074a77885c8033006416b80150fee007488f8105205e093c01c95b909de44741eb86b52a6241ec79f8fc8820b007474c911f020a05ba00cc019002a164c30d86450a1e0f5c35a953120560d440ad95df035204bc7ae8f071e7a3c6c04886e883533c447a38f791e4a0104242811306ca1f6c8d3928482b70e6c712401982b6577c00c812f1eba3c1c79e82b51eb50066aef8351002a1fdc051812f1eba384c7ad8f611c223834277847d020a00645b4940d07f6038c2c08583083e1064991412f8b2604ba0adc0150fee53ba069c01b01a63b5c897914b002a45cc1cb828900964352069c01501a6056c0b9c3d72b160d2409c848d2d5e5bfa0adc0d307ae1ad4a98902b02b644a425482dc82b7020400a87f702e6577c0ad417387ae1ad4a98902b002a04440b98397036d05ce35a83d7112206a487a40d381a609dc0b983490d6e1ccc397865f0cc60b24894911b224e41f481891a51f950b2600a812902e60054992824d021e005404e81b79fae06dc8a24173945605cc16e912884ef034c00a82c9069204ac35b82770e5e197c3319325049b0c0c18281e104990b2606982c922523d9c8a291612ebe4122164c0d3010200540b9912d1e9a446c893903106a600e4b70426fa3123f2a0b9c01501a9056e7b583951eb104a6aef8f6b1eb23bcc7b293c51e11035607f80d52bbe3dac7ac902d1de5035604e8fd7228640ec8a4934f215a15ac1d7409da8ca1d243aa839725ae03548c4809c81ab0d047f140d3802a1fdc094815b01aa44a48b58f6722c2425cae58119007a0d448a28ec700fa1d243f387b90b02160c065c397255a4e0496b80d30195056e70d8e6b1d3a3b1462596550232105c1c992d681ab04a400a80d5021e04d416440d5825237dc022801505ea0d2435b952f02ca1cbc54186f906664aec308858d2b56056c2df826f01aa05ca17ac9290593) (q (ReplayFast.packedGroup 6 0x32c7f59167023e04640e4909c8197095408786b706923bfc507872f0dc2089412a93c90692043c065815502c9032e00a854d0196096408c8283224d0356866811920c9032e8b28119046502760358019013a032c9608015033d032e96095a107ae1ad4a988489259604dc0409409091200549e480e1085e096409380390d6a3bfc00a8ea50e921d540b384a703c64dea04ec06b002a02747f5800122e5027606a806b00321adc1a48eff0e5e1b8404e93c9044a3ad49978e3e813b032c00c80d500d60d2426193c9002a090c8a1809d224d090e1218fd71f960b36baf8f8c8487005416682bb03f2080c12142cda2ca4524896975f2099035603580190196020400a93c901aa0124216882f074a143cb8a841700fb0b3407d807d0e921d5416b91891f5e05fc7c642d781f640ec0bf90c0859b03ec869817f209903569e48081002a049c44987490eaa03540b34297aa864302148cfcb000244b2065c06b273200649e480a300d600540cc80cb265a059a065d3c909860d4401e8e3d00fa1d443a4874f109a1d543f391cf04de09fc141848102861ee425887e525ae12b42c0858309f620a443b80cb03f24f3c574855d0ba90a0e8a18a6f1fc5050e9e4827f007a01f43a487e70eaa1d443d383510902107c20c81430f7109fe1f783e71fad050e9e484c30b02160c0a180cb81963f5a0a1c5830b0207e453791c7279e3adc02a8053028609de422955b0e7909be00a806e84cb0554b50400387d2015c09a8165027e03d400191a884ab24a454d80fe849b045c08e909d1536413a119d09b153641320e4ca9b000241320d0c4172d35066612c8a9b024d05be46e8a9b053609fa0b3d12d04de446a04dc6e507d21dac03d813f0e92066442c406b813601ac00c93c9098606840b382bb040605bc1198349049906867b48ef31eb23d947b581f9258221b43f5416780324f2412a81671fce451c8b18a6f258244aa0b3c0192792020412a84c302ce3f8c7eb92c124be3f2a0b3c167021e01ec0e4875082cf07e40b3811d0341059e0b3811704ca462481d90890262450a132c1f90eae1d7450387a72c760b341074255a2de45248b292c12d1a44b204dc019279205bc03582030986026c15d834904aa3bcc7b581f9048509561018233049b07d4121cd2b1a3a2cf427d82831066516c5439198813701ac00c820303ce026c96e8f6a813702049e481230136224c1218233a2de45244f78fe8839b401c826903b1f1a412c24083530465026e9e4824d2792130c768916f1daa45247f4904d153601ec12a909b0ea21d240a1814109021e9c3aa809b235a13ec0fb882d0f6e0cec0e6821284c7200c2cb4167980a059c58e4259a13642247d08a6f20f909568a4876b1fd1093603d82438e921d543a88ae525363f9c8c49146824f413481d8f8d14de40c2035c01927920fd4314806b02de05dc37280c920ea095449640c9a2c6450c7f183e9056501ae00c862907ea4f24093816f0dca01ac1a4961d2e7e197c343817703e224b4063866f065e215c45a810f2dfa11ec23592d504863bcc7ac886d0191090e973874f239e12c42108207a256446c0fdc9ef1f9507c61e5963f247905de75a8ecd1c7e27bc70b406b80324f240b7868b024e028c24e813d00d505be8b8914b1eda27bc7f5406b83ce020424e801902de45c47b686cd00d505be0f38081093a18a41fa86e5018e16442c7816f077601241d2836f262a47fc661416f87ea1b9406383cb10b20f3c24e83d902c21b52063c92d018e234a0abc1570c520fd427192270cc65872093c0192792049c8258f09207627bc7c64127893a0064093808f808a4f241d292f708822c441b983bb011e02fc3378af4824f0064b21862907ea4f2409386e502de0d2409a81651bee018c0ac923d125905be00c93c9024e0f6454d84c31252079c0b7817382ba058c42c83cd0da9049e093914a82df2e8c587816791be13ea047c04505220a5c447406384862422016c22d0a863582010c3512ccd006e1f196fa800307e41f78585080a23443ab80008033006c00a8019258201241ea882f074a10b497b850f2e2a105c010802d1f023ce418e8f12809700fc3c6402d802a05dc00e802d276e071c031804b21c6407c87990dc80c73ff48bf9183115a439a016cfe12196550c8af4021874a0f5497b92c1002a164cb2a806307ee0084016861b003a250c7ad8ef11e0e3d747b08f1b03f22792016c3d525ee4b0400a8ef31c2e3dac0fc89430345008600a83f707aa4bdc21692c10b26008430d801d1286007c03d87490e9600b4400952122ae3f6caa190c480c70e94b2a80492e2a20bc2948523113610b41ea93b700c24e941c7953908d20f0c1e291810c3a1a8c2e285fd0e6500862168063011e00848a290cf00ae072c2e7408f80c600543fb842d011b3f5c41a8fae8043018c417850f085a00542c981f9011a09641318265004207ec10381d30a86072c36b408d80c607e400a83f707aa4bdc21680fb2582250c04680790e92483cb839064811b450c82390950a9a0232031c01507ee0f5497b92c11fd245248b2916b209a3b4c8d289432135012e1f08e651e92018a00cc08f0032006c0b981671eae38ac7b68efd00965d9479c41678746006c0bb85930c360f5c00a804b02ce05bc8a08fd52a8642fa0b7c16f073607f46838db921c6) (ReplayFast.packedGroup 6 0x12741ec86fb00be1a1c10286c30c22199c27286730cf225541fb85cb00ce01a4041823f074e01c48dc8dd281071a1c04180c3082e027408c8f4d10da5b04797409da12e41f483280978a3a504a041c6fb05f20bbcb6f4067963a30745ed80e306321d9c50a887713d21b744a5881a80bf04d405182bb00be05d4163823f005203e403380690d1a2dbc6b280e304fa1da4914822e80cf2c7460d8bc917fa18b45dd405f8a6a017c034868d00ce37a2034d6ed1ed1019e28a809d02323d3202fc5351836303c346912b0a36434202ec13500c6011437d9615012e5be4361910904721bd402e8af51be901760b0864d038900b624e800b0df602043668691067a0174016890100b10176040833d0d22127437d86cd026601663368c1a805b002c02296f9012e01d437d86cd0e8600b402c818d030a212202cc03500d2017c03380ae805b5be4040833d0eb20a346cf401987320162005c02d0032002c00a805d0106012400e93c9085a0e947b18fe122be01cc8654083a792007400a915f1ec64494b598fe080bb0064016800b0b26186c02e83a507aa01241b885232e2a595498a86e10d461ca4397846902c213a202ec019279200b40058015003a01747a580191c6e020c78395df2952105c21094091eb5020e016805d0032002c54d801d1e363d2c1a880151ec23bc47068e111c6e2174a9783551e7901ce0fc942923be1d240e3875500e601448e3405d805a007400580150032020c0ab805d02e63f249a7949d1fb105ce1f1801d02ae4a1caeb4157803a410c7c596b3205d020e00c8a9b005a002c00a805d0106023e00e8fc91fbe3e7ca4e94271fb252244004083a95e20043a5808303f249d2041c01d22464244712946722a10176016801d001600540e4800100b30e6c7e4400b80b200b400c808f00163b3400e81a1003a4f2482093c91fba457402e800122b5017696093c9229e4b9c3a491a71fba3b04345908f261204fc0f985ff241e431a005c02d011e006402e801d279203a47068ef11ec60f8c0058f610af207e410195cf13aa020c24f910680174f24778868b1e3612042bf81f325da002c8fc405d805a023c02c8019003a4f2496082a71c723f847ec8f8b05324b9c7de805d0e9209941a48fdf234e3e7cb179309117a228c52440a1882e128c95c8ab680bb4b9c08f83a52caa4b041fa86e50d1601741a4973f0d0e1acc12b81f107725bf40e0953502ae4c2a047c02d0032023c00e955f003a4f240b9408f80324f2402c802d003a023c016801d00324f24050810d9f920f8c08640a1af2a00b2047cf071e9634a4778405d8d16017202cc02d0032028402c808f018f04d40634233868e0d0c13a40c796221d0c402408f803a031c119801d011d08661538fd8811f023c10c40c7826a18dc22081e519da2ea42528cfa80b30164016801d00325c340168059003200749e48f63054e3f8202cc02d003a028400c8059018e08ce9e494d1229d031e00e80c704334f24a688f5a818f007406341e3af2a3f32063d3c929a25e5488e405980320284016801d00b2068409a834902ca04fc00e8a9b279244848478fdd073604641f18ee107fd01660508059003204d41a4816502b200b400e8df715364f240318f1b1e96031c24083512bbe57c47b0405980324f240508019026a0d240b28159027e00b400e8df71536018c06380592f2a3f2202cc3e328de2b9400e805902325e5483d4059803a23fc602807b00fe1d2402c81c985e2448a063c3492d760fd437281f11259028600c802d014229a406393bf03920074b7a41c9803a5c3400e829903c5031e063802d0032028400e81c927923d8a0e4c0a1005a006454d84c3279229a4185874b100200740519093071a454c08b8401026e23a458e40c7805a0064050801d2e1a1274366821914d102860168019018e4efc00e80a104663b340e48f7084670284016801d0032031c9df8939014200b400e8019018e023e9df93c9011e11047ec826322a10286016801d018e00640508ecd034200740e4c0452792023c1d292f70c5e2c447608fdd22b60ed41dc86632a6a550ca4a9617218d0286016801d018e006405081c9003a078e34a93c9011e383477880831ec10286016801d0032031c14c93bf15364f2404780a11f7a0e3487e85f100fd033e28a80ce83434f247af40c7803200b400e80c7034207269e48f3c8343005c00e93c92f2a43a20cfc3ff10021f7428a82e106c21a1c0d040c7805a007400c93c9018e44840b9cfdd07c60ba2063c019005a2a6c00e81732792067c05184c3071a072492a81170ea21d2c4268801080213e4416896d01c62c7409b83d91fb2031c133915083933d2c1938f5a82e712741ec802d003a006454d93c9018e072400b90e91e7a3ef483690fd06a2519c24087531c45031e1fa86e502e6031c1e783cb0daa058442c41c9871a00740e482e72241072600e869505ca3a547e480832245067e7cf907b1e365adc84741159f3e3c6c153908e81c31454302409da0ca145c6f4406ba1320454825402d803202747b6806b1c36385c01686b706921cbc370822500320274070806a805b03841ea8081002a3dac9e4842d105e4bdc7ac8f2f035a476c0168f0881c34f24065cef31eb200547b5886d205902760358019013a043c06595a109120204965824c8197027403580150032))) (q (ReplayFast.packedGroup 6 0x1a3c170409daf2a00b204bc00b0df61b3401680cf012e027477a801d051e3d6a04ec95103c5025e346839b0a2a36dc97f83a315ca0e344039420810b047c34692e7133a1d3c1d896d6806f535c3a687df0ea21e44022885b27b60e4c20b816c8063138402b90c0805b00b47f3802d1de600c404b80371c7e39047e58f8d013a0d44b6e93c90d0e3f94b3c8417085e028c7d096cb010a03843f287491fd21654b3740a3acf2105c7208e3f0272123cb899533233a02bc7d7409d84d23f2a01bc1392c063f2c7d7851d006d025e0168ef300620f6404b82a91f95025e005813500c6025c37d8fcb1fc63e8401e868d023257648898c1b11fa13c42bc86c31fca192c7f4409795364e9caf38fcb1fc63f9420b80971f5d00c600580810d1e00b437d803100ba019c3478fcb1f1a224c052875080e30e8cb2a8c750145019e1d1935120563804b3e80e5155e04940d2405d80161bec921403180160204347833d005a1bec018805d00ce04446218fca80cf123c09695331f96019ca3880ec80cf02047f28f8d023a306c5f288eb02361194183405d810204dc0988fa1022e49ba018c00b0102017407f8031125101767e591011fad00c654d8fe51f96208c7f1402d801600b49e480311ed244ac8b4805d00e2412c8b1806721321534a11936a80cf4f248b483ed07464ffc3a887490f4e1d54935832480bb3da401e93c922d24f1c1684031805a4f24005803100ce017470b8e1b1e9a3d9c1a883ed013a02d478e848501b61a1cb3c842f01c23dac0fc85790385038609c83a3279201841f992df0a92019419684610465036e9e48f671e3a121458d40b5827201747a68e1b1c2e123cb89953303e657ac79780af808e06f2034c47d1635017602e8139279201a413c912880bb4f2402e868d015b02d48b0405d80ba00e473e8e49076202b43d891d3224d02b61d893ff0e9e473c15c82b280cf00c4005802d27921bec040833d0d1e02bc70b8e1b1e9a3c247b3806701463c74048814502264e743bd80a595ca5882051c48f025a54cc1d1800b0df60c8c0a9816119b252d40de81ea80cf1b3416a8dd880bb5b748184031801600b49e486fb278e4d44018813500c637dc033805d013b3d347b38f6506a211f41f6868d163501760e3867b00b9019e09a8063008a10f4b82405d80ba01eca6b81df224d01760e383a3279201843a887490f4e056c109820d07e64b7c2a48065066e07b44a6845908c2187491e85ef15821bb43398a97060500c69e3800b07461bec040868f00ba38043a1967c805b019c051809d1e1200b40188f5907d2002c7a680ad008202943439679082e04e492c83bb076a036c7a640a582723c240528165027e4f643928756815b3d943468f6506a23c240568f1d09022c6a056c155025602940b2409d8062028c005802d013a04e40f4868724b259e41da83bb015a0384818903b024e535c1f481ae815b05540b7947927fe119c3a887a70649027600581e90d1a0322018c0a3001600b437d8081067a1a3c05580af1e9a3c24020809d01da3c74089849d098601640998163096a2d6466c8d8d08f202b40188d4c8267044c5f28b1d180a05844ac84f717022f244168141045613fa076c155064502761c9809c815f002c040868f03d102ae36680ff00b1028e01684c3014602ac057849d01da2ce467d87ad01c502be0168a9b001602bc78e8f4d1eca3d6424083510d1a0fa458d40af805a02ac00580c9026a2a6c34696dd20fa446c24081191752306c179800281572a6c022800b0df6020419e868f00ba2f9c8f5902b1c020ed448d86410d8a19cc300924d02b2273c0788cd9127a11ac209405d8016020419e86fb0d9a24a402c402d80ba00b47b4904b00724dcc8a340a581560bcc4ac8b391752029465d40ab96de343c60d80a505d6359204ec5152c5900b602e802d00160324055809d0d0e1a3c04081392cf2105c05780e11e3a3d347b38f5906a201040a2805727d64f642ca836681c34ffc2a68751180a1e9c3869264815f412478490312076401c1a8894500ae16549f5409d815e04e404e80e11e3a3d9c0a2848507da0332070c6fb0a9a301460d8ba905e615045f288a10e0e3072057c081015e07a478e8f670de63d62057d0491e12029c80340ab805a017406480ab0d0e02bc7a689ef223502be09684bb082e123c25e83bb076a027402080af01b73d644368363205a1f6c5628f6a815f04b425d841727fe4d643a8874907261e9c3aa8325027e4f6402d40ab805a017406480ab03d23d32055c09d008208c40968068813b0b0482440698a2a00da02ec02d00161bec034916300161bec02e8069808a47f202ec045005a002c7b291272286458401e807900ae1d443a487c90eaa4d349ec9095027e5be402e81c5044e020414d82d280cf3da4895805fa6ea451a016c49d0016017c038868d005a572c033806902ba027407087b120fa52cc635409da0923c2480380db2075019e00f881700ae0532016c02d0256002c02f806680e33da489591690fc2412a034c6fb00e241247849031110a11f44534067893a019c346806900e2047c7a68083858a3d9a038c49d0df62c7460d807117ee108405587b122525e6c7a64071966618fcb694069893a412478482c32061019e7b4912b22d23f1c441904a80bf00b424e800b00ba04d403180a30576) (q (ReplayFast.packedGroup 6 0x3dc477c80c11eee100440087ff103a1fe403493c91eee3be4024959103a20e8403092df1156113422c93cd028a3c8c03a93c71e1e1ddc00b80b1077204ea038d3c900b201c47f78ff507be548423e952310023e4c40e84af097d01c60249591038e4f2402c83e3016901769e48059009256440e3819500ba030405a8ef880d302dc7be405d80ba3fbc7da84071fe901761f1938503a9016627a84f322e900ee01692c10076009401f802d1ed2458c0a580591fce0124ac88637038e412c14992e6807700b4960802521a200b401f8f6922c650a43a487f90ea21e443d38fe707420184024800b2792564401d9169038e0274278847d07da084c7a4904b23a645bc380878325bd00fe01692c100ba002c01f8025005a00747af8fdd229e0f8c27a931b2a462004820874b0c6e556400b405d801600fc012801d1ebe3f748638741229d00fe0129147005a4b040129163007e060c7b44059804a458c00586fb002e1b34348833d00b100fe012823680771bec00b869100e1009601692c1005a00fc01d804900161bec00e80250d1a017431b8069017e019c8dc959080d31a3400e806700d234343848cfa80d30124ac881cf00c223bc1d2819325aa0ed41de83b9243e11dc445848701621e72033c21901d10176347868d00ce0a9c7a04025807e007401683a50076002c37d805d0c6e01a404280bf0d8619dc33c91e7276e037457a91e7042a097412d8625004a07fcaae82fd0216007c4b34085874a02ba034c6fb01760e946db8df10ace37a46878193276e031a01fc02d074a002c01d803f0c6e02b403493c9010a3d940f48fe2810b02147798f6707da11f4055c1b3001a2c6a034c00b0df600b401d803f015a01a431b83a50156032405c8cfb015e54642a08d9302b2479c4ff8c9304ba233a05cc0851de63d6410f8f66810b02141589048815702b4034800b0df600b41d2803b007e02bc05f86c30cea18dc06480ab01ba479c3a189ff042a18947fd825d04b6009487f850f122207fcaae859d01720bf442189670ea624d49ff81cc815f1bec23c843f0d8619cc3c4951901e102b6005868d1fc603249e480ac80d300b400580af074a36dc5b78af706ba0ddc9e4839d0fe61dc407180cf1eca3bcc7b383ed00d1033e04280391c920aca057c03f015e3762063c5610ace15b46f68de903623292057c03b005a18dc1d2800b00921bec0648177015602bc05dc0dd1b3e02fc8dc8af5194a097412d820b03fe34d2057d65511de11dc6f8845f0e1e367c1a1889881571bec16a8085110900fe005803b005a1bec36680810d1e0cf40558d9f02c612fa01dc03f001600b41d292c1007602ec77580af1e6102ee01d802d25820e9401f800b06ba02ec9db93c9038e030407e8f6f09e6100440088070ffe281c3d387f9042613cc28b8cf1101a062c8cd859d089a0ec438084d481830f8c1ef8ef68177002c01d802d074a00fc074801d01fa0f8c778403b805a4b041d2803f001600ec05d93c9032a030486b90170072419a060c08502d203f205dc01d21863eb4057c3e301f900ee960803b20f2419c05793b72792071c6f08fec815f00749608218810b021497384170ea2546c572850f25fd00fe005802d25820e9401f8f651fc64334a1487510f4e213439f826722ca07a406493b707e654e40e3853d0426145c385856e813b0e940248441026a201455b80c1044e143c1d98624807f002c37d802d25821a34038868d0df6031c01f90151e5e4ffc042899d01f6047c3a883b115ca0284988403f813a00fc28b80f2813b3c24a1485172bea1d42038c1eb00e1019e346868f1f8100b6033802d0016027402380af003a44849e495912272071c1ef84f31fa202d64548400815f019c016800b003a02d47af93c9074602bc7bb40b580ce00b401e80b5279225447fa839b1ca102d600e89511fb90276033802d001602747a990bb003a44849e480b522710276033802d013a3cd4bb28ef8813b00f4016806700160d2c9e489511f6a0ff47fa406780ce0274016800b1dde00747a593c92e163d4205bc1f901ad02961f08e6480cf00b400e809d00ce0aec00580a5016e05d47e493c91f9e0f7c2799067080200e44008f890e96580c330910503c502de00e8fc927923eac7e780b58076419a052c2a70059027604e802d001602949e483a304be0a3c77b80af89e607f2052c09d005a028eaef801d13e63bc204bc01d10b901c63668d0e80cf025c016800b00ce3cec00e8f4b27923d441ef84f306b21004b9d8807008e1e9cac881c704a5019e04b80671f76019c016809700160cf4038804701464f24ac881c71f9e084c1ef84f306ad028e1c680a280cf00b400e809700161bec1f180a521d24f24b7292d1080200e440090210e964f1c03382b500f5029601683e3012e002c37d833d00e2011c05193c9074656440e382130f421e9c3a5880728de4954200813f017613cc191908081471a3c19e801d0df6028c057807b00fe1d2c0528801223e13cc20040af9246161c12740a5872603b483d92550ea22b943d3859d0ad6084a051c6cd0f4a0162038c00b0d1e0cf4016801d012e1bec0f580a31a1e3364366816300e204c41278ba8814707ac6878cd92b1225840b180b6812f025c01680cf013a0ce400586fb07c6028c9e480672c46145478683591e05028e00e83e31e7a) (ReplayFast.packedGroup 6 0x941ec800300ea01841f9894d008a076c9e3959107464f242a4818b03a2073ca9c845908c222ac91385df0bb60fcc4a681db0162110c8df80af0c3a00cc7a184e509de264a058c4790e42197c5cf8531254a08f40c28035131a264c25189aa815f0fcc4a68443237e1874019867909ca0cd44c2898102ba0afc46a407580ea000a038c1e7001617dc01283d9000601c403083f3129a01140ed959107464f240c580652a7203142308469244e00cc8ff84e507362622056c38d29de3d6a041c03d234239241af807e80eb00741c680751e7a59cc00b4075871a53bc00e82e51ebd01c61c6810480d30fcc03080452b220e8c9e4818b018a102c032953908d2126c10884e5006500b611681cb0a2e09c2001c00b00061bec012c5fb002a17e2010ce332169000e00180211e9a0054148402186a2000c00a80251eda3d947798f6b03f20fbc06593c91ece06a423e80211e5e54bc152802c80433d949e48f6708fa00547798f6b07de0082016cef303460a2c04540258006005401293c901a600b40239591038e535c02187491fd23f8c9d88fe480870a4ca6b402da7920e8c030801506a200b47f48fe31fca3ebc4358a40805b005471e82bb29ae1d443a487a70eaa00b40fc91c7279e083caad831128761f4c9078e772ae100b69e4916521a6056c9e3851b215a4132012c025002a38f40168fe91fc63f5c1cb934f033204640a192d6804b00543fb8351004a3fa47f18fe51fae07d423e8e88804b00549ba96b32291000e00585f70016010c9e485fb0d16000c83e911b224e3d347e581190135000e021800b004a17ec34593c906a2000c7b48ef31eb23d9478e83e90a2a5df2001c00b0bf61a2c03483492d0e458c7f3914702964264baf84810006412a034c08104aa51943a8874d15ca1f7c0348fe70136451a034c5152b3e59a48a1402580864f24012912b223607ec7a6402580864f240128f6d1ed23d9479786e50a2a21b4b6091cd03961a1c34a87e301021cfc1a488250ae9009602193c9001617ec29a802505760d24034404380e2010c8958fcb04e644a2021c00b03b6152403083f3074647a42fd92df0cb211642ed945f08c201949138043008e5644b0b80a50102071c03a80831ed1029635380330cbe1874155833502ba0c0c0c7830480eb535c3a887a7034e535c3a88075010b09047f14075a9ae1d4457280748087002c2a4806107e60e8c8f4945f0bb6175c96f84590bf60f640ed8535011a07ac04080431ed23d947a68f2f0a2a1a541bf81ef1a123c241e884e5278e126a021c081010a010a046c06107464b7c32c846100ca489c22c83f323d2152435380330cbe198c30e888b03a60aac9a88335297a057418140858102535c3a8874915ca00ec03a8fe722d243443ba82db213101d628a966880e301c47b48ef31eb23d947b38f4d06a60fa423e927880e3081cb43805f1fcd01a601e806900f21d343ef810900bb14544a2841723421a1c02e8b671b1e228c5fa815d18cd01a68688fc726fd017628a8181234100c60188fae804b02040128043a256449c85a94290a2e1d445729668804b0204a6b875115ca00ec0918025008659a47e390f4808714541af969080771e443d38ae522c608d486640258246535c3a791cf25ae1e3c7e3400b80864b0402e8043004a00ec1ea91f10a4614a400a800b0df60e8499e804927925644a2880d1003606440e391b9274a01c403481f903ae3eca038cf6f09ea0622034d1df2032554c86b405d808600ec012800b267a4f2403480eb1fc9010e01d802500164f24021403fa6760e4c201403b804a00ec216803f004a01d400a800b00764b0400e8070807f009401d842d004a0054005803b00ea00741ea8049258220bc97b850f007e0174796831d1e0d017600e805900ba430a01fc01d007e3d8203ac075004a00ec216808504fe0232042c0151fd101d601d92c1004a00ec2168025007601d413f80851eb2027641a8f2e810b01d49cc829723121d5c3a5807781f650a403b90cd023e405203ac0151ed638cc8694069802a03ac8678f672a8645aa01dc025002a002c021803b00d2568400e80751de23f7c7de833d041101d600e83d72b421bec1f1807500023d2c1a8808502aa506cb5180df042e0c8a042ce111c1a3cf41aa8f1a80eb0074ad08f6121fa448c19e81f3036901a60058025008600ecad08081067a00540348ef304123fa2034c00b004a010c01d95a101020cf413781f900ea01a488d4075a31206743ae4069836a3d6201dc00b0076009400a801d00d201d47e48ef11fb23f7c01e84f507c203bcadc95231f7a04647c595e71f3d01d60128015001600ec00e806900ea3d84273826080eb0f8c000801d2246454401e84f501de56e4a9190fd0232410caf3909080d300ec00e800b004a005403480719de23eb47ec8fdf09ea0292034c03b003a002c012801507c601a47ad8f61263620043cb815e80d30074000803e80bb0f8c00e84f52a461d0480940599cda0e4c039403fa1921d048a8403b804a002c021801500763bcc7e58fd71fd23f8c13f803f1f422a6c166403f804a00547f48eab1de500ee0128015007600b40948f4c807700940058043002a2a6c01d8f651eb23dac78e918909020c4a01dc025005b00041374025805a4b04005803b005a00fc0128ecd00ba0e849e4805900e2)))) (q (q (ReplayFast.packedGroup 6 0x6e77981f3003600847b4801507ae1ad47b5953107de3c74a25879b0f2e1d7442382ad0d9e07cc04583b7027e3d9c1f8924c8043386c02393af0afe20e48eb81dd2b220a7c15b8f1c80373bcc0f98f5910da29ec7b4902d04dd00660218037004200f400c93c929de0f7c00d4019803a0064b548fde808b0f5c35a81db03c25684a8f958b29ba4c94246848b2b821cb43299524806f008400a8043003a00dc9e497950d323fd2021c951004100be03083f3129a011c11d4021807a0034001800b0042080c0178fe903ea00942fb86b507ae54c47d096ad010204e40f0952f2d962e52017c00d005e011c1368042805f0084b59806e8043005401096871fcd008600a800b00420094006805d008e0204a6b87510f4e00bc0089344805f535c12087508043005401e80211fae5eac7f34021802a00f4afe805e801b002c010800d1e563bbc0f9816b0396114c3ca8869002a3d52006c0210016003401780451f565d847e940458042002c006802f0f6a000490790bc805f0054434857f054e50147d5400d801a0086010802f008a0a847758f3705ee4fe2022c015008a3bac1868f34808b5d945908ef8805f3cbc779816b2e923da400a8f6b27e63a2a010c02f004200f403c874b100221bc1cd93f92d723eda017c021007a0054437979507365ae47da4021804200bc7d796b321a500be0b5802f27e6555a017cfe90396010a010c03d002a0084afe90d0804306ac28e817c802307cc7f3400d80423f2a001c011001a3d3c7e68003000244d2001c003002200347e683e31e9e00a60058015243621a2006c00b000600440148eef005e3d5401281f9003a3d2c7028e0927923d44a90847d2af2201c3ff8f190f4e1d549e391c7279e3c14006805500a604fc0a496db09065a842c08f3b024221f4211841b04ed00be001801100523bbc00a8f53003a3d2c9e497191ea100a60018011003a00bc0148fd31f920f840318f892a4613bc1fc4029805e0044001802900ea4f2400082c8805300a401780110006002c012804500e901fe1f183af2a5201fa022c04527924f1c041952f00020872041c08303f2016483095792171020e85e8407227501d600e80718002448a014c029005f000c008801d005e3f240318f8925ce1d2c9e488012a423f3a031c01d1f924f249e38fcf1f3a54845269104805f002c0018011002a0a9c4344011805e004400180631e16002c77a83e300e23dcc0fc801d1eb64f247b78041074638747108351004a0e6ca75941129521ffc2888519082e10743aa848308f24f3c3e6871b0e42080c43d8d251a3e2ba46914071802a588c7b84063800600bc031895104023fc2031c02f00060054031402f8022000c0178071002a38dc03a8083062a3b9a041ce37062a3c440fc839b27920e8c786820309de347a03ac01d1e0e577c4ba4071805e0044001807100ea3be477396232792030203ac3e3062a0c347874071803a3c1c7788d291ebd00be0018011005e00544a8839b269e46bc72e8f94805f00bc0058025000600742fb8071006e01d402ec34900c20fcc4a6804703b60e8c2a4818b00ba564203ac01d006e4f24a7783df1e8601d47fa407192a2000a02ed53928be116423096170bb60292017c00300222544440402383b60fcc1d195390bb6177c046401180460044001802f1dea0f8c09a839b2c7a53ac79888010ffe08fc3ee87550186105c43c402f8046004409a8003001600941a48165027e00bc11f952f0186105c02e83e3066100be008800b004a0d2409a816500060074011804500c60054017806d815e3f62031d4d71bfa01760f18fee80470044001802300ba002c0368015026a009404b951f005e059202ec023002204d402280030016076c03182c72bce00942fb809906920594034959127920e8c1f985490316074435088f52caa0174a9c4069803a028c7af406380460044001813500c60f6400581db004a17dc04b85352e724f1c1d1818b03de595422c806924ad01b6a9780248047008c0018011002a04d400580252a3e0594041802fa78e4f24541812e8047008c014c5f70015008e001801d002204d4022800b03b600a401782c7047e009401180990692059401b959107460fcc2a4818b129a08840e895390d42017637380a4806f5e547ee402f80060044014813500c60f6400581db004a14d402e94e107b607bc0178061278e062c034894d08b2495a017c01d069600dc7d64029807a04d4022800b03b60f8c0388095058e08fc0128029005e02640618349082e0594a3483930c4a59549f2961706560c0c39086a70a9201b2038c3e300bb04d415d80450016009429a86fb0692059402e93c72b224f241d18a8300ca074a02ec05d069d0046001801d002201c400a8351015a38dc7ad8ef51c4238747a08f73278e0d5478f40ad800600440388015015902be00e915100b2430a056c0ad2b9a53ba056d3c7279206da008c071002a011400180ad278e56449e481c7036e38dca7588070f4e08340f98ee91df6004477640ad8016009400a8083011f007400a8e371de23d8417b94ea810700f4a6b874b1002020c54d839b2d72023a041c7d929d501d609186952ab2020c41d40718006007403880ad015e000c9e393c900e902be00b8fc12d6e3d0203ac0751fde42841db917480eb5e541868ef480e301c40f3800b0bee) (q (ReplayFast.packedGroup 6 0x53a008d2c1074a32b413d8229021e01ec3a88ae50022004c82990d90ace00e40bf40138ace1672008c29910fa437c6f08ff4800f000c0248005279256441d2800b004a4b040408007002a10b441793952e2a06b42d785ab274a03fcb6a8469001a0cdc0b187e9174e15845d5400d8e5a4c94a6d40078102000c00293c92582001c7b28f671ed21a547b2847d1de60fb40554007801617dc001800507e648d42ed81db074a0094b2a8065031611849138081009256440e392c1000e002447d807b0ea21d3c57287a7239e0834006808522c5003604080b3002100260ba8441162212fc55b872102ba03940c982cb09d5001e00192c1001617dc1f992350bb6076c1d280252caa01940c58461244e01249e49591032a074c47d80770cc61d443a7872d08f22b943d387910076473c343841714aa004a002c003074a01240028007001a0054216882f2e2a4e5c287841701d238dc00e8ef11ec23cf47838f2d03f204840e5876500124fea006c007000a002c0128003071a17dc1d2965503b603a400e8f5f1de23cf434a800d003212fc78381210e2e3d7434585ff1e3604fc9f2930901521de4028875a803300741d29655021e057438b85ff1eb9003679e8f2d005a3c1c588871b26ce0032003c00500060e940058081000e0054216882f272e06b42d791db1eb23dac79782851e11001e00585f7071a001400183a5004a595496081db1de63d947ac8f6900ae001c00c80ff1e12009c34585ff1e3a04fc240809101e9009e0018ef31ed23d6402b92c103663d9a00cc441156e143c1114007852a3da2002c003074a002c0129655258201240ed8005003a001c00a842d105e5c549cb8225035a16bc2cf85ab0052006437080271f7a43f402c90aa80330e940249715082e4e5c00a92c107ee250c00c8a2b01b100a600e806c804f556409187510f4e006c396846909d2057448f401bacaa0cdc90b829c80330e949cb842d035a08949608943145604f447688d50d064d8a003c0050016076c0018025003a4b041c685f70032006c0158029004e43dc0038016805700741d2965525821a2c2ff8a2b027e4f9403d80a90e9201443aa91a7010e3e7c7ec947f1f15009e00e92c10052009c033914e804f0074013802189de548c820401b8016000c01280050bee006400e92c1004200a43458a2b027a006c7de92b32ef6005a00dc1eb003a00ac14c801a8057431c82081cb017900a600e92c11e86455414c914c80430014001801d25820a1c00d802709de3ef49c290aa8037007496080668033076c00e83a52caa012497b844116220ed41dc83bb156e4e9c38d8663001a4d9c07284bf0a4e02a4a4a810f032e0144311807b0be61d240f681070055003622092f7074a0124402810102ba5bf2002c00325820e940248081000a0054216882f2e2a4e5c287841701fe01f2002c0032582002c01285f7000a03fc1c68081074a59541ae81db00f61d443a4874f15ca1d548d391cf001a006400d868b0bfe04fc9f28021010e014405440219fc63e849848f8c803745840599168803303fc040807b0ea21e443d38ae50df607ac009868b027a2e8c5ce801909f6026c41687ed073900663c887a715ca3f9c11a8fae8027433c11a9168801b000c960800b004a17dc00280ff010201ec3a791cf0ea22b941d2800d0026451c05991428027000c960800b000a03fc040807b0e9e473c3a487550ea22b941c683a5002602cc15940139fce00448d6400d80f61d4400192c1007611f4122807b0e9e473c3a88ae50f1e02841284005874a5954960804903b64bdc2208b11076a0ee455b93a70e36198c494807b0ea21d2457280052a6a5bf4a4a815d01ca2012002c75508822adc28783a508e24bdc1dd83bd076a0e34024810101f2027c2cc891100a217cc0f68089236a3f9a001c003000a00340058025003200740098f4b1dde006c7aa85f703f20f5c01086b504063ceca988f1905b20a7c7a8848907e254d49008ca7136e168c1e8401b803a00140018f4b00c2382c0058025001a011c0ed801510d227cc1c992df08ba564402e8f51056e3cec1db8f1880270064001800b004a00140068047002617dc1eb80210d6a1ed4a98801b1f763e7408b96a71081006e00e801b00c24f2481584a900fe0a2200dc0711f91004e00c800300160094002800d002a21a400d806107e6253402381db2792564402e82b7054e3f3c7dd8f9d0afe0f7c2428117053e1df43fe8013271d006e0058005002a21a400c801d0219006600c80051f963a740018f4d00160094006804703b64f24ac89129038e0adc1f6907d2966006c89681f927f9006e9e4912900ba029c0404019800a00647e5911b07d2059c89683c90eb900660028fcb22360fa40148f4c800b006c00c800d0006002c0128005004217dc02e8068800b000c0058025003600641a8800d008e00dc0028e370bee0f5c35a9531007a3bec7768ee90b0a0e6ca2587990f361f7c3dd847b259612dc09b841729563b9a002c061002a0fcc4a680431df23bb49d7857f1072243c8eb8005008251ac773829f0d3e3ba2021c04707c600f60f994eb100e1e9c9a24037803600640058037011e17da01bc0190006577c00d8015071a0074174819f0635006e00c80031de607cc006800b03b6009400d8081004217dc7b48a7b00ba21b2010c0150089) (ReplayFast.packedGroup 5 0xc00a800907a65e74009400d801600342fb8003085a0f94007400d801a001400580250692000c0ed801500120f4c09c86b9009e534cac58447086a0f2c2468809002e0066297973306ea11b4019401785f6079439694bd061100360058025000a000c0068017085a00242fb401787ca000c002800b004a0034004800f801e3ebc41a8fe8801f07cc000920f21a500361e987d68013001400580250006076c004800f001a005c008c049074a59542ff815927ca0042006c00d00321a2c7f190470a9a026a00cc68b002a00643458015013627bc035400d802a0032007c009000a002c012800f0056130c0ec83e5002a0d4c0138fe71fc63e3453692e6804f0ddc00a80c907ca009a015c0050006002c0ed801a804f486c0b8401b82560d2402483a52caa05940a881532c2e0046a4a866311dd003e00a800f002200667f396cb1f5e4b247c640118986076407d83e506a60ddc02b80770ea21d243a98ae50f4e1e443aa87b9037e00c49a693d9235a072c84a90991cd2401c0a4814703ee084c04985170af615f42ce817b0d265062007c01502560d240b2813f00ee1d243aa93d91fce3f8c7d78f8d0a2e2a3a004c005001600941a48003026a0024008801702ca04fc25f801500323f9c7f18faf1f42145c0e5800e8033026c9ec8a0b01a9005e00a8013a2d227bc7f24011802a0994af3800d843645a2004c005026a0ddc00184c30545001e9cc85f6800b000c96083a50092002c0ed8025000a56449e481c7000e002400a83d5085a20bc9ca9715035a143c2d785ab274a105cb6a8469002200347a38f2900963c0a006c1c725820e94024800d00361e84009878b1e62531478540138f421e9c3b0878b100e54840bc8f32802300447a1801321e613bc80793851f0d004e857910f00b23f02008c00d00361e843a59559049100260038003000a4f241d2800b004a595496081db0bee01940c58461244e0044060801300123d047768f43145e005a009c3f3246a0e9403293c900925644960819503d6091c0e9866308f200cc21f8687062e004c7768f2901ee005a009c27b020608a40098f711e623c2c2b38280802713bc7bb8f33005a3c32008c1db074a5954032818b08c2489c96093c9002200247a1801703ce004c1538fc080270f7c23e84ef2a4226548d54009809256440e881db031611841d2802f07e648d42ef85db2caa0194913845900c24b0400481e700262adc50e847901ca061c29783bd0e4200d4a6d82af0f39004e21f8469049600cc18b833502ba32b2008c3f3246a0e9403292c1009256440e393c9032a07ac12381d30cc611e40198417087e1a1c18b80112566))) (q (ReplayFast.packedGroup 4 0x13bc8ab90c500e63f6a003c0030016001c007c00b00060014012800f00360d240ed83d30d72013ca69958b0796123421a88090031006e007800b004a001402e80230002003c00a800b004a000c002801d03b6004400d80e7022a009c8a7802122a9009e00e8067220a1d2c400952104d5008e00180050c6e003e002800b004a008c0008015003a003c7ee8e33218d003e000801d054e15fca028fac801300747329523202500060058003001200047ac800f0bee3dac1ea933d272a47c4797831f1e11003e000800500123d640058025001b017401140018012002c001800d0bee003c99e914900023f5a007c00b004a001400685f70d6e000c1ea80090692012400780610742005e9b09395037647c42d7852327925644180918700274c9494096d4801f452414b8fd6801b003c002800b004a000c0ed8011000a00540058009001e009402e800c801f0054004800500160094011914703724302006cfd700b6451a004c003001200347b5854307ce002c2fb8ef3007e0272006c0032582002400180051de6002c01281db001a3d9c00880091eca002c012868b1e3a120400a8f6907d20d4c0cd8f2e801b002400a82cf1ed1002600580090bee000c006842d1fd20ddc13f800e801b002c00485f7000610b41f4800e801300340058025000a) (q (ReplayFast.packedGroup 3 0x5400480070002002c001804903b60e94b2a83f72e2a250c20b801d1eba3d6c00f887c801f000c003800101d200747ae8ef12e323d7a004c00b004a001400187fb00124f240008009003a001c0018f5b2732001c002800b004a0994000801d1e36120477883e3026a0d240b2813f019a3d7a004c00500060e9415e93970099001e00192c100160094002800f0bee1adc00183d506920124003806107424cf400b40078016003c2fb8025000600140038009085a006635b83490092076c1d2882f2caa0894b8a85af0dc21cb423494bd09d205741844009800e0004005800f0bee000c3fb842d003a01241d280290012) (ReplayFast.packedGroup 2 0xc960800d0012002c012800500060e94000933b00310006006800b03b6000c00280250bee00449e48007000200747788f5f01ee3cb2006c00f00060e840308009000a002c01283490092564400680150d6e4cf49b0882f037616bc9d28013060100360058025000a00342fb400f801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41950 : (runProg 6 (evenMask 217) (s41950,get4 s41950 0) p41950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h52 h56 h68 h72 h80 h85 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u71 := (R u80 (R u72 (R u68 Z384 68) 72) 80)
  have u70 := (R u80 (R u72 (R u68 Z390 68) 72) 80)
  have u88 := (R u80 (R u72 (R u68 Z396 68) 72) 80)
  have u104 := (R u80 (R u72 (R u68 Z397 68) 72) 80)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,Z7177,(R u1 Z3 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4460,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5172 u112 112),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2924 57),(R Z6046 u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z318,Z3890,Z7357,Z318⟩,⟨(R u27 Z1399 27),Z4600,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z5335,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3149 121),Z6392,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z651,(R Z4176 u56 56),(R Z7706 u104 104),Z651⟩,⟨Z1548,Z4724,Z1548,Z1548⟩,⟨(R u121 Z2516 121),(R (R Z5493 u22 22) u112 112),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3268,(R Z6903 u70 70),Z3268,Z3268⟩⟩,⟨⟨(R Z909 u22 22),(R Z4322 u22 22),Z7846,(R Z909 u22 22)⟩,⟨Z1788,(R Z5069 u56 56),Z1788,Z1788⟩,⟨(R u37 Z2712 37),Z5705,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3456,(R Z7036 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3747,Z7238,(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4496,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2135,Z5191,Z2135,Z2135⟩,⟨(R u57 Z2947 57),(R Z6079 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z455,(R Z4076 u76 76),Z7385,Z455⟩,⟨Z1457,Z4632,Z1457,Z1457⟩,⟨Z2339,Z5409,Z2339,Z2339⟩,⟨Z3184,Z6546,Z3184,Z3184⟩⟩,⟨⟨Z690,Z4216,Z7738,Z690⟩,⟨(R u91 Z1580 91),(R Z4924 u76 76),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2566,(R Z5547 u56 56),Z2566,Z2566⟩,⟨Z3301,(R Z6927 u70 70),Z3301,Z3301⟩⟩,⟨⟨Z931,(R (R Z4354 u22 22) u56 56),Z931,Z931⟩,⟨(R u68 Z1848 68),(R Z5094 u22 22),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2781,(R Z5749 u56 56),Z2781,Z2781⟩,⟨Z3546,(R (R Z7060 u71 71) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,Z7262,(R u1 Z44 1)⟩,⟨Z1351,Z4532,Z1351,Z1351⟩,⟨(R u108 Z2158 108),Z5239,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2979 121),(R (R Z6140 u71 71) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4110 u76 76),(R Z7531 u104 104),(R Z507 u76 76)⟩,⟨Z1504,(R Z4662 u112 112),Z1504,Z1504⟩,⟨(R Z2381 u112 112),(R Z5442 u22 22),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3204,Z6592,Z3204,Z3204⟩⟩,⟨⟨Z735,(R Z4254 u22 22),Z7768,Z735⟩,⟨(R Z1629 u16 16),(R Z4983 u76 76),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2597 52),Z5592,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3331,(R Z6986 u70 70),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z980 91),Z4386,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),Z5117,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2801,(R (R Z5798 u56 56) u112 112),Z2801,Z2801⟩,⟨Z3591,(R Z7122 u71 71),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,Z7310,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1382 91),(R Z4564 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2205 108),Z5276,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u108 Z3094 108),Z6232,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z4140,Z7559,(R (R Z586 u4 4) u16 16)⟩,⟨Z1532,(R Z4694 u56 56),Z1532,Z1532⟩,⟨Z2425,(R Z5464 u22 22),Z2425,Z2425⟩,⟨Z3240,Z6678,Z3240,Z3240⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4290,(R Z7803 u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1733 u38 38),(R (R Z5029 u76 76) u112 112),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2655 52),(R Z5643 u56 56),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3413,(R Z7007 u70 70),Z3413,Z3413⟩⟩,⟨⟨Z1139,Z4420,Z1139,Z1139⟩,⟨(R u37 Z1961 37),Z5138,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2840,(R Z5852 u112 112),Z2840,Z2840⟩,⟨Z3637,(R Z7144 u71 71),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,Z7182,(R u1 Z9 1)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4468,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u121 Z2093 121),(R Z5176 u112 112),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R Z6063 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4051 u76 76),(R Z7362 u104 104),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1403 27),(R Z4608 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),(R Z5366 u112 112),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3161,(R Z6501 u104 104),Z3161,Z3161⟩⟩,⟨⟨Z668,Z4184,(R Z7711 u104 104),Z668⟩,⟨Z1552,Z4732,Z1552,Z1552⟩,⟨(R u121 Z2529 121),(R Z5497 u22 22),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3276,(R (R Z6909 u70 70) u104 104),Z3276,Z3276⟩⟩,⟨⟨Z914,(R Z4330 u22 22),Z914,Z914⟩,⟨Z1812,Z5076,Z1812,Z1812⟩,⟨(R u101 Z2729 101),Z5716,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3465,(R Z7043 u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,Z7243,(R u65 Z28 65)⟩,⟨Z1318,Z4508,Z1318,Z1318⟩,⟨(R Z2140 u44 44),(R Z5211 u22 22),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2951 57),(R Z6093 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z473,(R Z4084 u76 76),Z7512,Z473⟩,⟨Z1476,Z4640,Z1476,Z1476⟩,⟨Z2348,(R Z5421 u22 22),Z2348,Z2348⟩,⟨Z3192,Z6552,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z698 80),(R Z4226 u112 112),(R Z7743 u104 104),(R u80 Z698 80)⟩,⟨(R u91 Z1590 91),(R Z4929 u76 76),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,Z5557,Z2584,Z2584⟩,⟨(R Z3311 u112 112),(R Z6948 u70 70),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z935,(R Z4360 u22 22),Z935,Z935⟩,⟨(R u37 Z1879 37),(R (R Z5098 u22 22) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,(R Z5772 u112 112),Z2788,Z2788⟩,⟨Z3551,(R Z7084 u71 71),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3821,(R Z7267 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1355,(R Z4539 u56 56),Z1355,Z1355⟩,⟨Z2163,Z5244,Z2163,Z2163⟩,⟨Z2998,(R Z6162 u71 71),Z2998,Z2998⟩⟩,⟨⟨(R Z511 u76 76),(R Z4118 u76 76),Z7537,(R Z511 u76 76)⟩,⟨Z1512,(R Z4668 u112 112),Z1512,Z1512⟩,⟨Z2387,(R (R Z5450 u22 22) u56 56),Z2387,Z2387⟩,⟨Z3208,(R Z6610 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z744,Z4264,(R Z7774 u104 104),Z744⟩,⟨(R u80 Z1648 80),(R Z4992 u76 76),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2632,Z5596,Z2632,Z2632⟩,⟨Z3372,(R Z6991 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u52 Z993 52),(R Z4396 u112 112),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u101 Z1899 101),(R Z5123 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2805,(R Z5812 u56 56),Z2805,Z2805⟩,⟨Z3603,(R Z7128 u71 71),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3866,Z7318,(R u72 (R u68 Z174 68) 72)⟩,⟨(R u91 Z1387 91),(R Z4575 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),(R Z5293 u112 112),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3106 57),(R Z6263 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4152,Z7688,(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1536,Z4702,Z1536,Z1536⟩,⟨(R Z2431 u112 112),(R Z5472 u22 22),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3247,(R (R Z6885 u70 70) u71 71),Z3247,Z3247⟩⟩,⟨⟨(R u1 Z833 1),(R Z4298 u56 56),(R Z7809 u104 104),(R u1 Z833 1)⟩,⟨Z1755,(R (R (R Z5038 u56 56) u76 76) u112 112),Z1755,Z1755⟩,⟨(R u52 Z2662 52),(R Z5656 u112 112),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3433,(R (R Z7013 u70 70) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4430,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1971 37),(R Z5150 u112 112),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2853,(R Z5858 u56 56),Z2853,Z2853⟩,⟨Z3645,(R (R Z7150 u71 71) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z7205,(R u1 Z16 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4476,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u121 Z2106 121),Z5180,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R Z6067 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4058 u76 76),Z7368,(R u1 Z411 1)⟩,⟨(R u91 Z1424 91),Z4616,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),Z5381,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3174,Z6522,Z3174,Z3174⟩⟩,⟨⟨Z676,(R Z4194 u22 22),Z7722,Z676⟩,⟨(R u27 Z1559 27),(R Z4907 u76 76),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2544 52),(R (R Z5505 u22 22) u56 56),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨(R Z3288 u56 56),(R Z6915 u70 70),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z921,(R Z4340 u22 22),Z921,Z921⟩,⟨Z1817,(R Z5084 u56 56),Z1817,Z1817⟩,⟨(R u101 Z2740 101),(R Z5733 u112 112),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3495,(R Z7048 u71 71),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7249 u104 104),(R u65 Z32 65)⟩,⟨Z1329,Z4516,Z1329,Z1329⟩,⟨(R u108 Z2145 108),(R Z5220 u22 22),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2955 57),(R Z6106 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z481,(R (R Z4096 u76 76) u112 112),Z7521,Z481⟩,⟨(R Z1494 u85 85),Z4648,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2354 u38 38),(R Z5433 u22 22),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,Z6564,Z3196,Z3196⟩⟩,⟨⟨Z704,Z4234,Z7754,Z704⟩,⟨(R u91 Z1597 91),(R Z4935 u76 76),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u116 116),(R Z5571 u112 112),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨(R Z3315 u112 112),(R Z6953 u70 70),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R u27 Z951 27),(R Z4368 u22 22),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1885 37),Z5102,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2793,(R Z5779 u56 56),Z2793,Z2793⟩,⟨Z3569,(R Z7089 u71 71),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7278,Z88⟩,⟨(R u27 Z1363 27),Z4546,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2188,(R Z5251 u112 112),Z2188,Z2188⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6191,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4126,(R Z7543 u104 104),(R u27 Z531 27)⟩,⟨(R Z1521 u22 22),(R Z4678 u56 56),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2398,(R Z5455 u22 22),Z2398,Z2398⟩,⟨Z3214,(R Z6621 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u80 Z751 80),Z4274,Z7785,(R u80 Z751 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4997 u76 76),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2641 u116 116),(R Z5610 u112 112),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3378,(R Z6996 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z1029 68),Z4404,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1904 101),Z5128,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2829 u56 56),(R (R Z5839 u56 56) u112 112),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3615,(R Z7134 u71 71),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z3875,Z7347,(R u72 (R u68 Z186 68) 72)⟩,⟨(R u91 Z1391 91),Z4582,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u108 (R Z2271 u76 76) 108) u112 112),(R Z5297 u112 112),(R (R u108 (R Z2271 u76 76) 108) u112 112),(R (R u108 (R Z2271 u76 76) 108) u112 112)⟩,⟨(R u57 Z3123 57),Z6366,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z630,(R Z4162 u112 112),Z7694,Z630⟩,⟨Z1540,(R Z4710 u56 56),Z1540,Z1540⟩,⟨Z2438,(R (R Z5481 u22 22) u112 112),Z2438,Z2438⟩,⟨Z3258,(R (R Z6892 u70 70) u71 71),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z866 65),Z4306,(R Z7816 u104 104),(R u65 Z866 65)⟩,⟨Z1761,(R (R Z5053 u56 56) u76 76),Z1761,Z1761⟩,⟨(R (R u52 Z2670 52) u56 56),Z5671,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3439,(R Z7024 u70 70),Z3439,Z3439⟩⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),(R Z4444 u112 112),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z1995 101),Z5155,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2857,(R Z5869 u56 56),Z2857,Z2857⟩,⟨Z3658,(R Z7161 u71 71),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7210,(R u65 Z20 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4486 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2122,(R Z5187 u56 56),Z2122,Z2122⟩,⟨(R u121 Z2943 121),(R (R Z6071 u70 70) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4066 u76 76),(R Z7374 u104 104),(R u65 Z441 65)⟩,⟨(R Z1446 u76 76),(R Z4624 u112 112),(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R u101 Z2322 101),Z5403,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,Z6536,Z3180,Z3180⟩⟩,⟨⟨Z680,Z4204,Z7732,Z680⟩,⟨(R u27 Z1566 27),(R (R Z4914 u76 76) u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2555 52),Z5526,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3294,(R Z6922 u70 70),Z3294,Z3294⟩⟩,⟨⟨Z926,(R Z4346 u22 22),Z926,Z926⟩,⟨(R u52 Z1824 52),(R Z5090 u22 22),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z5737 u112 112),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3521,(R Z7054 u71 71),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,Z7256,(R u1 Z40 1)⟩,⟨Z1345,Z4524,Z1345,Z1345⟩,⟨(R u108 Z2154 108),(R Z5231 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2975 121),(R Z6134 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z495,(R Z4104 u76 76),Z7526,Z495⟩,⟨(R Z1499 u85 85),(R Z4656 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2377 u112 112),(R Z5438 u22 22),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3200,(R Z6572 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z713 80),Z4246,Z7760,(R u80 Z713 80)⟩,⟨(R u24 Z1608 24),(R (R (R Z4962 u22 22) u56 56) u76 76),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2592,Z5588,Z2592,Z2592⟩,⟨Z3321,(R Z6958 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u91 Z967 91),Z4378,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),(R Z5111 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2797,(R Z5785 u56 56),Z2797,Z2797⟩,⟨Z3575,(R Z7094 u71 71),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3841,Z7285,(R u1 Z103 1)⟩,⟨(R u91 Z1378 91),Z4554,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2198 108),(R Z5261 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6202 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4134,Z7554,(R u91 Z555 91)⟩,⟨Z1527,Z4686,Z1527,Z1527⟩,⟨Z2406,(R (R Z5460 u22 22) u56 56),Z2406,Z2406⟩,⟨Z3234,(R Z6628 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u80 Z760 80),Z4282,Z7790,(R u80 Z760 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5008 u56 56) u76 76),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,(R Z5621 u56 56),Z2646,Z2646⟩,⟨Z3385,(R (R Z7001 u70 70) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4410,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z1957 u70 70) u104 104),Z5133,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2834,(R (R Z5848 u56 56) u112 112),Z2834,Z2834⟩,⟨Z3620,(R Z7139 u71 71),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3881,Z7352,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1395 27),Z4592,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R u108 (R Z2275 u76 76) 108) u112 112),(R Z5321 u22 22),(R (R u108 (R Z2275 u76 76) 108) u112 112),(R (R u108 (R Z2275 u76 76) 108) u112 112)⟩,⟨(R u121 Z3138 121),(R Z6372 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4170,Z7700,(R Z643 u5 5)⟩,⟨Z1544,(R Z4716 u56 56),Z1544,Z1544⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z5489 u22 22) u112 112),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3263,(R (R Z6898 u70 70) u71 71),Z3263,Z3263⟩⟩,⟨⟨(R Z904 u22 22),(R Z4314 u22 22),Z7836,(R Z904 u22 22)⟩,⟨Z1773,Z5061,Z1773,Z1773⟩,⟨(R u37 Z2703 37),(R Z5691 u112 112),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3446,(R Z7029 u70 70),Z3446,Z3446⟩⟩,⟨⟨(R u24 Z1158 24),Z4452,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2016,(R Z5165 u112 112),Z2016,Z2016⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z6031 u70 70) u71 71),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3666,(R Z7166 u71 71),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z7178,(R u1 Z5 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z4462,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5173 u112 112),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),(R Z6048 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z320,Z3891,Z7359,Z320⟩,⟨(R u27 Z1400 27),Z4602,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2290 37),Z5340,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3150 121),Z6494,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z663,Z4178,(R Z7707 u104 104),Z663⟩,⟨Z1549,Z4726,Z1549,Z1549⟩,⟨(R u121 Z2519 121),(R Z5494 u22 22),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3270,(R Z6906 u70 70),Z3270,Z3270⟩⟩,⟨⟨Z910,(R Z4324 u22 22),Z7848,Z910⟩,⟨Z1791,Z5072,Z1791,Z1791⟩,⟨(R u37 Z2714 37),(R Z5710 u112 112),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3460,(R Z7037 u71 71),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3749,Z7239,(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4498 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2136,Z5192,Z2136,Z2136⟩,⟨(R u57 Z2948 57),(R Z6082 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z459,(R Z4078 u76 76),Z7386,Z459⟩,⟨(R u21 Z1461 21),(R Z4634 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2341,(R Z5412 u56 56),Z2341,Z2341⟩,⟨Z3186,Z6549,Z3186,Z3186⟩⟩,⟨⟨Z691,Z4220,Z7739,Z691⟩,⟨(R u91 Z1584 91),(R Z4925 u76 76),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,Z5549,Z2573,Z2573⟩,⟨Z3303,(R Z6929 u70 70),Z3303,Z3303⟩⟩,⟨⟨Z932,(R (R Z4355 u22 22) u56 56),Z932,Z932⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z5095 u22 22) u112 112),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2783,Z5760,Z2783,Z2783⟩,⟨Z3547,(R Z7062 u71 71),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,Z7263,(R u1 Z45 1)⟩,⟨Z1352,Z4534,Z1352,Z1352⟩,⟨(R u108 Z2159 108),(R Z5240 u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2980 121),(R Z6146 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4112 u76 76),Z7533,(R Z508 u76 76)⟩,⟨Z1506,(R Z4664 u112 112),Z1506,Z1506⟩,⟨Z2382,(R Z5443 u22 22),Z2382,Z2382⟩,⟨Z3205,(R Z6606 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z738,(R Z4256 u22 22),(R Z7770 u104 104),Z738⟩,⟨(R u80 Z1635 80),(R (R Z4984 u76 76) u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2600 52),Z5593,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3337,(R Z6987 u70 70),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z982 91),Z4388,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1896 101),(R Z5120 u112 112),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2802,(R Z5799 u112 112),Z2802,Z2802⟩,⟨Z3593,(R Z7123 u71 71),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,Z7311,(R u65 Z129 65)⟩,⟨(R u91 Z1383 91),Z4568,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2209,(R Z5285 u112 112),Z2209,Z2209⟩,⟨(R u108 Z3097 108),Z6254,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4144,Z7560,(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1533,(R Z4696 u56 56),Z1533,Z1533⟩,⟨Z2427,(R (R Z5466 u22 22) u112 112),Z2427,Z2427⟩,⟨Z3241,Z6703,Z3241,Z3241⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4292,(R Z7805 u104 104),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1734 u38 38),(R (R Z5032 u56 56) u76 76),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2656 52),(R Z5647 u56 56),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3415,(R Z7008 u70 70),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4422,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1962 37),(R Z5141 u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2841,(R Z5853 u56 56),Z2841,Z2841⟩,⟨Z3639,(R (R Z7146 u71 71) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3706,Z7185,(R u1 Z10 1)⟩,⟨(R u24 Z1206 24),Z4470,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u121 Z2096 121),(R Z5177 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),(R Z6064 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4052 u76 76),Z7364,(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1404 27),Z4610,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),(R Z5369 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3166,(R Z6502 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z669,Z4186,Z7718,Z669⟩,⟨Z1553,(R Z4904 u76 76),Z1553,Z1553⟩,⟨(R u121 Z2532 121),(R (R Z5499 u22 22) u56 56),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3277,(R Z6911 u70 70),Z3277,Z3277⟩⟩,⟨⟨Z916,(R Z4332 u22 22),Z916,Z916⟩,⟨Z1813,Z5078,Z1813,Z1813⟩,⟨(R u101 Z2732 101),(R Z5718 u112 112),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3489,(R Z7044 u71 71),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z7245,(R u65 Z29 65)⟩,⟨Z1319,Z4510,Z1319,Z1319⟩,⟨(R Z2141 u44 44),(R Z5214 u22 22),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2952 57),(R Z6098 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z474,(R Z4088 u76 76),Z7513,Z474⟩,⟨Z1477,Z4642,Z1477,Z1477⟩,⟨(R Z2350 u38 38),(R (R Z5427 u22 22) u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,Z6558,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z700 80),(R Z4228 u112 112),(R Z7745 u104 104),(R u80 Z700 80)⟩,⟨(R u91 Z1591 91),(R (R Z4930 u76 76) u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,(R (R Z5568 u56 56) u112 112),Z2585,Z2585⟩,⟨Z3312,(R Z6949 u70 70),Z3312,Z3312⟩⟩,⟨⟨Z936,(R Z4362 u22 22),Z936,Z936⟩,⟨(R u37 Z1880 37),(R Z5099 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,(R Z5773 u112 112),Z2790,Z2790⟩,⟨Z3563,(R Z7085 u71 71),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7269 u104 104),(R u65 Z69 65)⟩,⟨Z1356,(R Z4540 u56 56),Z1356,Z1356⟩,⟨Z2168,Z5245,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6167 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z512,(R Z4120 u76 76),Z7538,Z512⟩,⟨Z1513,(R Z4670 u112 112),Z1513,Z1513⟩,⟨Z2388,(R Z5451 u22 22),Z2388,Z2388⟩,⟨Z3209,(R Z6612 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z745 u16 16),Z4266,(R Z7775 u104 104),(R Z745 u16 16)⟩,⟨(R u80 Z1651 80),(R Z4993 u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2633,(R Z5601 u112 112),Z2633,Z2633⟩,⟨Z3373,(R Z6992 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),Z4398,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u101 Z1901 101),Z5124,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,(R Z5813 u56 56),Z2806,Z2806⟩,⟨Z3604,(R (R Z7129 u71 71) u104 104),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3868,Z7343,(R u68 Z177 68)⟩,⟨(R u91 Z1388 91),(R Z4576 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2257 108),(R (R Z5294 u56 56) u112 112),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3112 57),(R Z6264 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4154,(R Z7689 u104 104),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1537,Z4704,Z1537,Z1537⟩,⟨(R Z2432 u112 112),(R (R Z5474 u22 22) u112 112),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3251,(R (R Z6887 u70 70) u71 71),Z3251,Z3251⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4300 u56 56),(R Z7810 u104 104),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1756,(R (R Z5039 u76 76) u112 112),Z1756,Z1756⟩,⟨(R u52 Z2663 52),(R Z5659 u56 56),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3434,(R (R Z7014 u70 70) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z4432,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u37 Z1972 37),Z5152,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2854,(R Z5863 u56 56),Z2854,Z2854⟩,⟨Z3649,(R (R Z7151 u71 71) u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z7206,(R u1 Z17 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z4478,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u121 Z2109 121),Z5181,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2940 121),(R Z6068 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4060 u76 76),Z7369,(R u1 Z415 1)⟩,⟨(R u91 Z1425 91),Z4618,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),(R (R Z5399 u56 56) u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3175,Z6524,Z3175,Z3175⟩⟩,⟨⟨Z677,(R Z4196 u22 22),Z7725,Z677⟩,⟨(R u27 Z1560 27),(R Z4908 u76 76),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2552 52),(R Z5506 u22 22),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨(R Z3290 u56 56),(R Z6916 u70 70),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z922,(R (R Z4342 u22 22) u112 112),Z922,Z922⟩,⟨Z1818,Z5085,Z1818,Z1818⟩,⟨Z2753,(R (R Z5734 u56 56) u112 112),Z2753,Z2753⟩,⟨Z3496,(R Z7050 u71 71),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3764,Z7251,(R u65 Z33 65)⟩,⟨Z1330,Z4518,Z1330,Z1330⟩,⟨(R u108 Z2147 108),(R Z5221 u22 22),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2956 57),(R Z6114 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z484,(R Z4098 u76 76),Z7522,Z484⟩,⟨(R Z1495 u85 85),(R Z4650 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2361,(R Z5434 u22 22),Z2361,Z2361⟩,⟨Z3197,(R Z6569 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z707,Z4236,Z7756,Z707⟩,⟨(R u91 Z1598 91),(R Z4940 u76 76),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2589 u116 116),(R Z5573 u56 56),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨(R Z3316 u112 112),(R Z6954 u70 70),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u27 Z954 27),Z4370,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5107,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2794,Z5782,Z2794,Z2794⟩,⟨Z3570,(R Z7090 u71 71),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3833,Z7280,(R u1 Z99 1)⟩,⟨(R u27 Z1365 27),Z4548,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2193 u44 44),Z5253,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6194,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z532 27),Z4128,(R Z7544 u104 104),(R u27 Z532 27)⟩,⟨(R Z1522 u22 22),(R Z4680 u56 56),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2401,(R (R Z5457 u22 22) u112 112),Z2401,Z2401⟩,⟨Z3219,(R Z6622 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u80 Z753 80),Z4276,Z7786,(R u80 Z753 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4999 u76 76),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2642 u116 116),Z5615,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3380,(R Z6998 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z4406 u56 56),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1936 101),Z5129,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2830 u56 56),(R Z5841 u112 112),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3616,(R Z7135 u71 71),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u76 76),Z3876,Z7348,(R (R u68 Z191 68) u76 76)⟩,⟨(R u91 Z1392 91),Z4584,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u108 (R Z2272 u76 76) 108) u112 112),(R Z5316 u22 22),(R (R u108 (R Z2272 u76 76) 108) u112 112),(R (R u108 (R Z2272 u76 76) 108) u112 112)⟩,⟨(R u121 Z3132 121),Z6368,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4164 u112 112),Z7696,(R Z639 u5 5)⟩,⟨Z1541,(R Z4712 u56 56),Z1541,Z1541⟩,⟨Z2443,(R (R Z5484 u22 22) u56 56),Z2443,Z2443⟩,⟨Z3259,(R (R (R Z6893 u70 70) u71 71) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z878 u85 85),Z4308,(R Z7817 u104 104),(R Z878 u85 85)⟩,⟨Z1762,(R Z5058 u22 22),Z1762,Z1762⟩,⟨(R (R u52 Z2672 52) u56 56),Z5674,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3441,(R Z7025 u70 70),Z3441,Z3441⟩⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z4446,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1996 101),Z5156,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,(R Z5870 u56 56),Z2858,Z2858⟩,⟨Z3660,(R Z7162 u71 71),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,Z7212,(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4488 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2124,(R Z5188 u56 56),Z2124,Z2124⟩,⟨(R u121 Z2944 121),(R (R Z6072 u70 70) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4068 u76 76),(R Z7375 u104 104),(R u65 Z443 65)⟩,⟨Z1447,Z4626,Z1447,Z1447⟩,⟨Z2325,(R Z5404 u56 56),Z2325,Z2325⟩,⟨Z3181,(R Z6538 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z681,Z4206,(R Z7733 u104 104),Z681⟩,⟨(R u27 Z1570 27),(R Z4916 u76 76),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2557 52),Z5527,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3295,(R Z6923 u70 70),Z3295,Z3295⟩⟩,⟨⟨Z927,(R Z4348 u22 22),Z927,Z927⟩,⟨(R u52 Z1830 52),(R Z5091 u22 22),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5739 u56 56),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3524,(R Z7057 u71 71),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7257 u104 104),(R u1 Z41 1)⟩,⟨Z1347,(R Z4526 u112 112),Z1347,Z1347⟩,⟨(R u108 Z2155 108),Z5235,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2976 121),(R Z6136 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z504,(R (R Z4106 u56 56) u76 76),Z7528,Z504⟩,⟨Z1500,(R (R Z4658 u56 56) u112 112),Z1500,Z1500⟩,⟨(R Z2378 u112 112),(R (R Z5439 u22 22) u56 56),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3201,Z6580,Z3201,Z3201⟩⟩,⟨⟨Z716,Z4248,Z7761,Z716⟩,⟨(R u24 Z1617 24),(R (R Z4964 u22 22) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2593 u116 116),Z5589,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3322,(R Z6982 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u91 Z970 91),Z4380,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),Z5113,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2798,Z5787,Z2798,Z2798⟩,⟨Z3578,(R Z7118 u71 71),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,Z7286,(R u1 Z104 1)⟩,⟨(R u91 Z1379 91),Z4556,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2200 108),(R Z5264 u56 56),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3052,Z6214,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z557 91),Z4135,Z7555,(R u91 Z557 91)⟩,⟨Z1528,Z4688,Z1528,Z1528⟩,⟨Z2420,(R Z5461 u22 22),Z2420,Z2420⟩,⟨Z3236,Z6654,Z3236,Z3236⟩⟩,⟨⟨(R Z776 u71 71),Z4284,Z7794,(R Z776 u71 71)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5014 u76 76) u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2649 52),(R (R Z5634 u56 56) u112 112),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3386,(R Z7003 u70 70),Z3386,Z3386⟩⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4412,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1958,(R Z5134 u56 56),Z1958,Z1958⟩,⟨Z2837,(R (R Z5849 u56 56) u112 112),Z2837,Z2837⟩,⟨Z3632,(R Z7140 u71 71),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3883,Z7353,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1396 27),(R Z4594 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,(R (R Z5323 u22 22) u56 56),Z2276,Z2276⟩,⟨(R u121 Z3142 121),Z6380,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4172,Z7702,(R Z644 u5 5)⟩,⟨Z1545,(R Z4718 u56 56),Z1545,Z1545⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R (R Z5490 u22 22) u56 56) u112 112),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3264,(R (R Z6899 u70 70) u71 71),Z3264,Z3264⟩⟩,⟨⟨(R Z905 u22 22),(R Z4316 u22 22),Z7840,(R Z905 u22 22)⟩,⟨Z1785,Z5065,Z1785,Z1785⟩,⟨(R u37 Z2706 37),(R Z5694 u56 56),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3447,(R Z7030 u70 70),Z3447,Z3447⟩⟩,⟨⟨(R u21 Z1160 21),(R Z4454 u56 56),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5167,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z6032 u70 70) u71 71),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3668,(R Z7171 u71 71),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,Z7179,(R u1 Z6 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4464,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u57 Z2067 57),(R (R Z5174 u56 56) u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),(R Z6061 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3892,Z7360,(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1401 27),Z4604,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),Z5357,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3155,Z6496,Z3155,Z3155⟩⟩,⟨⟨Z665,Z4180,(R Z7709 u104 104),Z665⟩,⟨Z1550,Z4728,Z1550,Z1550⟩,⟨(R u121 Z2523 121),(R (R Z5495 u22 22) u56 56),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3271,(R Z6907 u70 70),Z3271,Z3271⟩⟩,⟨⟨Z911,(R Z4326 u22 22),Z911,Z911⟩,⟨Z1799,(R Z5073 u22 22),Z1799,Z1799⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z5713 u56 56),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3462,(R Z7039 u71 71),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R Z7240 u104 104),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4502,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2137,Z5196,Z2137,Z2137⟩,⟨(R u57 Z2949 57),(R Z6090 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z471,(R Z4080 u76 76),Z7387,Z471⟩,⟨(R u21 Z1467 21),(R Z4636 u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2342,(R Z5413 u56 56),Z2342,Z2342⟩,⟨Z3187,Z6550,Z3187,Z3187⟩⟩,⟨⟨(R Z694 u16 16),Z4222,Z7740,(R Z694 u16 16)⟩,⟨(R u91 Z1585 91),(R Z4927 u76 76),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2574,Z5550,Z2574,Z2574⟩,⟨Z3305,(R Z6930 u70 70),Z3305,Z3305⟩⟩,⟨⟨Z933,(R (R Z4356 u22 22) u56 56),Z933,Z933⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5096 u22 22),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2784,(R (R Z5770 u56 56) u112 112),Z2784,Z2784⟩,⟨Z3548,(R Z7065 u71 71),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3818,Z7264,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1353,Z4536,Z1353,Z1353⟩,⟨Z2160,Z5242,Z2160,Z2160⟩,⟨(R u121 Z2981 121),(R Z6150 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4114 u76 76),Z7534,(R Z509 u76 76)⟩,⟨Z1507,(R Z4666 u112 112),Z1507,Z1507⟩,⟨Z2383,(R Z5444 u22 22),Z2383,Z2383⟩,⟨Z3206,(R Z6608 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z739,Z4258,(R Z7771 u104 104),Z739⟩,⟨(R u80 Z1642 80),(R Z4988 u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2601 52),(R Z5594 u56 56),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3339,(R Z6989 u70 70),Z3339,Z3339⟩⟩,⟨⟨Z985,Z4390,Z985,Z985⟩,⟨(R u101 Z1897 101),Z5121,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2803,(R Z5800 u112 112),Z2803,Z2803⟩,⟨Z3595,(R Z7125 u71 71),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R Z7312 u104 104),(R u65 Z130 65)⟩,⟨(R u91 Z1384 91),Z4572,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2222,Z5290,Z2222,Z2222⟩,⟨(R Z3100 u116 116),Z6256,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4148,Z7565,(R (R Z588 u16 16) u44 44)⟩,⟨Z1534,Z4698,Z1534,Z1534⟩,⟨(R Z2429 u112 112),(R (R Z5469 u22 22) u56 56),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3245,Z6712,Z3245,Z3245⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4294,(R Z7806 u104 104),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R Z1735 u38 38),(R Z5034 u76 76),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2657 52),(R Z5648 u56 56),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3417,(R (R Z7010 u70 70) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4426,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1969 37),(R Z5144 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2849,Z5854,Z2849,Z2849⟩,⟨Z3641,(R (R Z7147 u71 71) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,Z7187,(R u1 Z11 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z4472,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u121 Z2100 121),Z5178,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R Z6065 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4054 u76 76),Z7365,(R Z326 u5 5)⟩,⟨(R u91 Z1421 91),Z4612,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z5376,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,(R Z6503 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z670,Z4188,Z7720,Z670⟩,⟨(R u27 Z1554 27),(R Z4905 u76 76),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,(R (R Z5503 u22 22) u56 56),Z2537,Z2537⟩,⟨Z3280,(R Z6912 u70 70),Z3280,Z3280⟩⟩,⟨⟨Z918,(R Z4334 u22 22),Z918,Z918⟩,⟨Z1814,Z5082,Z1814,Z1814⟩,⟨(R u101 Z2734 101),(R Z5721 u56 56),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3491,(R (R Z7045 u71 71) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,Z7247,(R u65 Z30 65)⟩,⟨Z1324,Z4512,Z1324,Z1324⟩,⟨(R Z2143 u44 44),(R (R Z5215 u22 22) u112 112),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2953 57),(R Z6100 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z475,(R Z4092 u76 76),(R Z7514 u104 104),Z475⟩,⟨Z1483,Z4644,Z1483,Z1483⟩,⟨(R Z2351 u38 38),(R Z5431 u22 22),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,Z6560,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z701 80),Z4230,(R Z7746 u104 104),(R u80 Z701 80)⟩,⟨(R u91 Z1592 91),(R Z4932 u76 76),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2586,(R Z5569 u112 112),Z2586,Z2586⟩,⟨(R Z3313 u112 112),(R Z6950 u70 70),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u27 Z941 27),(R Z4364 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1882 37),(R Z5100 u22 22),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2791,(R Z5775 u56 56),Z2791,Z2791⟩,⟨Z3564,(R Z7086 u71 71),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R Z7270 u104 104),(R u65 Z70 65)⟩,⟨Z1357,Z4542,Z1357,Z1357⟩,⟨Z2170,Z5248,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6168 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4122,(R Z7540 u104 104),(R u27 Z518 27)⟩,⟨Z1516,(R Z4672 u112 112),Z1516,Z1516⟩,⟨Z2389,(R Z5452 u22 22),Z2389,Z2389⟩,⟨Z3210,(R Z6618 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R Z747 u16 16),Z4270,Z7782,(R Z747 u16 16)⟩,⟨(R Z1654 u88 88),(R Z4994 u76 76),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2636,(R Z5604 u56 56),Z2636,Z2636⟩,⟨Z3375,(R (R Z6993 u70 70) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u52 (R u24 Z1007 24) 52),Z4400,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u101 Z1902 101),Z5125,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,Z5814,Z2824,Z2824⟩,⟨Z3613,(R Z7131 u71 71),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3873,Z7344,(R u72 (R u68 Z179 68) 72)⟩,⟨(R u91 Z1389 91),Z4578,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),(R Z5295 u112 112),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3117 57),Z6282,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z621,Z4156,Z7691,Z621⟩,⟨Z1538,Z4706,Z1538,Z1538⟩,⟨(R Z2433 u112 112),(R (R Z5477 u22 22) u56 56),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3252,(R (R Z6890 u70 70) u71 71),Z3252,Z3252⟩⟩,⟨⟨(R u1 Z840 1),Z4302,(R Z7811 u104 104),(R u1 Z840 1)⟩,⟨Z1759,(R (R Z5040 u76 76) u112 112),Z1759,Z1759⟩,⟨(R u52 Z2667 52),Z5666,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3436,(R (R Z7015 u70 70) u104 104),Z3436,Z3436⟩⟩,⟨⟨Z1148,Z4436,Z1148,Z1148⟩,⟨(R u37 Z1973 37),(R Z5153 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2855,(R Z5864 u56 56),Z2855,Z2855⟩,⟨Z3654,(R Z7158 u71 71),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3718,(R Z7207 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z1254,Z4482,Z1254,Z1254⟩,⟨Z2112,(R Z5183 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2941 121),(R (R Z6069 u70 70) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4062 u22 22) u76 76),(R Z7371 u104 104),(R u65 Z434 65)⟩,⟨(R u91 Z1427 91),Z4620,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),(R Z5401 u112 112),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3178,Z6533,Z3178,Z3178⟩⟩,⟨⟨Z678,Z4198,Z7726,Z678⟩,⟨(R u27 Z1564 27),(R Z4909 u76 76),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2553 52),(R Z5507 u22 22),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3291,(R Z6918 u70 70),Z3291,Z3291⟩⟩,⟨⟨Z924,(R (R Z4343 u22 22) u112 112),Z924,Z924⟩,⟨Z1819,(R Z5088 u22 22),Z1819,Z1819⟩,⟨Z2758,(R Z5735 u112 112),Z2758,Z2758⟩,⟨Z3517,(R Z7051 u71 71),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,Z7254,(R u65 Z34 65)⟩,⟨Z1331,Z4520,Z1331,Z1331⟩,⟨Z2148,Z5222,Z2148,Z2148⟩,⟨(R u121 Z2973 121),(R Z6126 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z491,(R Z4100 u76 76),(R Z7523 u104 104),Z491⟩,⟨Z1496,(R Z4652 u112 112),Z1496,Z1496⟩,⟨Z2374,(R (R Z5436 u22 22) u112 112),Z2374,Z2374⟩,⟨Z3198,(R Z6570 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z709 80),Z4242,Z7757,(R u80 Z709 80)⟩,⟨Z1603,(R (R Z4956 u22 22) u76 76),Z1603,Z1603⟩,⟨(R Z2590 u116 116),(R Z5582 u56 56),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3317,(R Z6956 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u27 Z956 27),Z4372,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z1889 101),(R Z5108 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2795,(R Z5783 u56 56),Z2795,Z2795⟩,⟨Z3572,(R Z7092 u71 71),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3835,Z7281,(R u1 Z100 1)⟩,⟨(R u27 Z1372 27),Z4550,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2195 u44 44),Z5255,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6198,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4130 u22 22),(R Z7545 u104 104),(R u91 Z550 91)⟩,⟨(R Z1524 u22 22),Z4682,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2403,(R Z5458 u22 22),Z2403,Z2403⟩,⟨Z3232,(R Z6623 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u80 Z754 80),Z4278,Z7788,(R u80 Z754 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5000 u76 76),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2644 u116 116),Z5616,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3382,(R Z6999 u70 70),Z3382,Z3382⟩⟩,⟨⟨(R u21 Z1057 21),(R Z4407 u56 56),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1937 101),(R Z5131 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2831 u56 56),(R (R Z5843 u56 56) u112 112),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3618,(R Z7136 u71 71),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3879,Z7350,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1393 91),Z4586,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 (R Z2273 u76 76) 108),(R Z5317 u22 22),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨(R u121 Z3136 121),(R Z6370 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4166,(R Z7697 u104 104),(R Z640 u5 5)⟩,⟨Z1542,(R Z4714 u56 56),Z1542,Z1542⟩,⟨Z2449,(R Z5487 u22 22),Z2449,Z2449⟩,⟨Z3260,(R (R Z6895 u70 70) u71 71),Z3260,Z3260⟩⟩,⟨⟨Z883,Z4310,Z7834,Z883⟩,⟨Z1763,Z5059,Z1763,Z1763⟩,⟨(R (R u52 Z2673 52) u56 56),Z5675,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3443,(R Z7026 u70 70),Z3443,Z3443⟩⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z4448,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z1998 101),Z5159,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2887,(R Z5871 u56 56),Z2887,Z2887⟩,⟨Z3661,(R Z7164 u71 71),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,Z7213,(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4490,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2126,(R Z5189 u56 56),Z2126,Z2126⟩,⟨(R u121 Z2945 121),(R Z6077 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4072 u76 76),(R Z7376 u104 104),(R u65 Z447 65)⟩,⟨Z1450,Z4628,Z1450,Z1450⟩,⟨Z2329,Z5405,Z2329,Z2329⟩,⟨Z3182,(R Z6540 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z688,Z4212,Z7735,Z688⟩,⟨(R u27 Z1571 27),(R (R Z4917 u56 56) u76 76),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,(R Z5538 u56 56),Z2560,Z2560⟩,⟨Z3297,(R (R Z6924 u70 70) u104 104),Z3297,Z3297⟩⟩,⟨⟨Z929,(R Z4350 u22 22),Z929,Z929⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z5092 u22 22),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z5747 u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3525,(R Z7058 u71 71),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,Z7259,(R u1 Z42 1)⟩,⟨Z1348,(R Z4528 u112 112),Z1348,Z1348⟩,⟨(R u108 Z2156 108),Z5237,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2977 121),(R (R Z6137 u71 71) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z505,(R (R Z4107 u56 56) u76 76),Z7529,Z505⟩,⟨Z1501,(R (R Z4659 u56 56) u112 112),Z1501,Z1501⟩,⟨(R Z2379 u112 112),(R Z5440 u22 22),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3202,Z6584,Z3202,Z3202⟩⟩,⟨⟨(R Z722 u70 70),Z4250,Z7762,(R Z722 u70 70)⟩,⟨(R u24 Z1621 24),(R (R Z4975 u56 56) u76 76),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2594,Z5590,Z2594,Z2594⟩,⟨Z3323,(R Z6983 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u91 Z971 91),Z4382,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1893 101),Z5115,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2799,Z5788,Z2799,Z2799⟩,⟨Z3579,(R Z7119 u71 71),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,Z7291,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1380 91),Z4560,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2201 108),(R Z5270 u112 112),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z3075 u44 44),Z6222,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z558 91),Z4136,Z7556,(R u91 Z558 91)⟩,⟨Z1530,Z4690,Z1530,Z1530⟩,⟨Z2421,(R Z5462 u22 22),Z2421,Z2421⟩,⟨Z3237,Z6662,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4286 u112 112),Z7795,(R u80 (R u72 Z805 72) 80)⟩,⟨Z1712,(R (R Z5017 u56 56) u76 76),Z1712,Z1712⟩,⟨(R u52 Z2650 52),(R Z5636 u112 112),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3388,(R Z7004 u70 70),Z3388,Z3388⟩⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4414,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1959 37),Z5135,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2838,(R Z5850 u112 112),Z2838,Z2838⟩,⟨Z3633,(R Z7142 u71 71),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3885,(R Z7354 u104 104),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1397 27),(R Z4596 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),Z5328,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3143 121),Z6382,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,(R Z4174 u56 56),Z7703,Z647⟩,⟨Z1546,(R Z4720 u56 56),Z1546,Z1546⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z5491 u22 22) u112 112),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3265,(R (R Z6900 u70 70) u71 71),Z3265,Z3265⟩⟩,⟨⟨(R Z906 u22 22),(R Z4318 u22 22),Z7841,(R Z906 u22 22)⟩,⟨Z1786,(R Z5066 u112 112),Z1786,Z1786⟩,⟨(R u37 Z2708 37),(R Z5702 u56 56),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3449,(R Z7034 u70 70),Z3449,Z3449⟩⟩,⟨⟨(R u21 Z1164 21),(R Z4456 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5168 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),(R Z6034 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3670,(R Z7172 u71 71),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R Z7180 u104 104),(R u1 Z7 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4466,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2086,(R Z5175 u112 112),Z2086,Z2086⟩,⟨(R u121 Z2931 121),(R Z6062 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4050 u76 76),Z7361,(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1402 27),(R Z4606 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2296 37),Z5358,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3158,Z6498,Z3158,Z3158⟩⟩,⟨⟨Z666,Z4182,(R Z7710 u104 104),Z666⟩,⟨Z1551,Z4730,Z1551,Z1551⟩,⟨(R u121 Z2525 121),(R Z5496 u22 22),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3274,(R Z6908 u70 70),Z3274,Z3274⟩⟩,⟨⟨Z913,(R Z4328 u22 22),Z913,Z913⟩,⟨Z1808,Z5075,Z1808,Z1808⟩,⟨(R u37 (R u21 Z2720 21) 37),Z5714,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3463,(R Z7042 u71 71),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7242,(R u65 Z27 65)⟩,⟨Z1307,Z4506,Z1307,Z1307⟩,⟨(R Z2138 u44 44),(R Z5209 u22 22),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2950 57),(R Z6092 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z472,(R Z4082 u76 76),Z7396,Z472⟩,⟨Z1470,Z4638,Z1470,Z1470⟩,⟨Z2345,(R Z5419 u22 22),Z2345,Z2345⟩,⟨Z3188,Z6551,Z3188,Z3188⟩⟩,⟨⟨(R Z695 u16 16),Z4224,(R Z7742 u104 104),(R Z695 u16 16)⟩,⟨(R u91 Z1586 91),(R Z4928 u76 76),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2577,(R Z5552 u112 112),Z2577,Z2577⟩,⟨Z3308,(R Z6931 u70 70),Z3308,Z3308⟩⟩,⟨⟨Z934,(R Z4358 u22 22),Z934,Z934⟩,⟨(R u37 Z1878 37),(R Z5097 u22 22),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2786,(R Z5771 u112 112),Z2786,Z2786⟩,⟨Z3550,(R Z7067 u71 71),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3820,(R Z7266 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1354,(R Z4538 u56 56),Z1354,Z1354⟩,⟨Z2161,(R Z5243 u56 56),Z2161,Z2161⟩,⟨(R u121 Z2982 121),(R Z6158 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z510,(R Z4116 u76 76),Z7536,Z510⟩,⟨Z1510,(R Z4667 u112 112),Z1510,Z1510⟩,⟨Z2386,(R (R Z5447 u22 22) u112 112),Z2386,Z2386⟩,⟨Z3207,(R Z6609 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z742,Z4262,(R Z7773 u104 104),Z742⟩,⟨(R u80 Z1644 80),(R Z4989 u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2604 52),Z5595,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3341,(R Z6990 u70 70),Z3341,Z3341⟩⟩,⟨⟨Z989,(R Z4394 u112 112),Z989,Z989⟩,⟨(R u101 Z1898 101),Z5122,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,Z5805,Z2804,Z2804⟩,⟨Z3602,(R Z7127 u71 71),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3864,Z7314,(R u72 (R u68 Z173 68) 72)⟩,⟨(R u91 Z1385 91),(R Z4574 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),(R Z5292 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3105,(R Z6262 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4150,Z7566,(R (R Z589 u4 4) u44 44)⟩,⟨Z1535,Z4700,Z1535,Z1535⟩,⟨(R Z2430 u112 112),(R Z5471 u22 22),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3246,(R (R Z6884 u70 70) u71 71),Z3246,Z3246⟩⟩,⟨⟨Z830,Z4296,(R Z7807 u104 104),Z830⟩,⟨(R Z1737 u38 38),(R (R Z5036 u76 76) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2661 52),(R Z5649 u56 56),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3432,(R (R Z7011 u70 70) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4428,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1970 37),Z5146,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2852,(R Z5857 u56 56),Z2852,Z2852⟩,⟨Z3642,(R (R Z7149 u71 71) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,Z7204,(R u1 Z15 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z4474,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u121 Z2102 121),(R Z5179 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),(R Z6066 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z406,(R Z4056 u76 76),Z7367,Z406⟩,⟨(R u91 Z1422 91),Z4614,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),(R Z5378 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3173,(R Z6504 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z671,Z4190,Z7721,Z671⟩,⟨(R u27 Z1558 27),(R (R Z4906 u22 22) u76 76),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,(R (R Z5504 u22 22) u56 56),Z2541,Z2541⟩,⟨Z3283,(R Z6914 u70 70),Z3283,Z3283⟩⟩,⟨⟨Z920,(R Z4336 u22 22),Z920,Z920⟩,⟨Z1815,Z5083,Z1815,Z1815⟩,⟨(R u101 Z2738 101),(R Z5732 u112 112),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3493,(R Z7047 u71 71),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7248,(R u65 Z31 65)⟩,⟨Z1328,Z4514,Z1328,Z1328⟩,⟨(R u108 Z2144 108),(R (R Z5218 u22 22) u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2954 57),(R Z6102 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z478,(R (R Z4094 u76 76) u112 112),Z7516,Z478⟩,⟨Z1489,Z4646,Z1489,Z1489⟩,⟨(R Z2353 u38 38),(R Z5432 u22 22),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3195,Z6561,Z3195,Z3195⟩⟩,⟨⟨Z703,Z4232,(R Z7747 u104 104),Z703⟩,⟨(R u91 Z1596 91),(R Z4934 u76 76),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2587,(R Z5570 u112 112),Z2587,Z2587⟩,⟨(R Z3314 u112 112),(R (R Z6951 u70 70) u104 104),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R u27 Z945 27),(R Z4366 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1883 37),(R Z5101 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2792,Z5778,Z2792,Z2792⟩,⟨Z3566,(R (R Z7087 u71 71) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R Z7271 u104 104),(R u65 Z71 65)⟩,⟨Z1358,Z4544,Z1358,Z1358⟩,⟨Z2181,Z5249,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6171,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4124,(R Z7541 u104 104),(R u27 Z522 27)⟩,⟨Z1519,Z4676,Z1519,Z1519⟩,⟨Z2392,(R Z5454 u22 22),Z2392,Z2392⟩,⟨Z3211,(R Z6620 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z749 u16 16),Z4272,Z7784,(R Z749 u16 16)⟩,⟨Z1659,(R (R Z4995 u76 76) u112 112),Z1659,Z1659⟩,⟨Z2639,Z5608,Z2639,Z2639⟩,⟨Z3376,(R Z6995 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z1018 68),Z4402,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1903 101),Z5127,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2827 u56 56),(R (R Z5819 u56 56) u112 112),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3614,(R Z7132 u71 71),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z3874,(R Z7345 u104 104),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u91 Z1390 91),Z4580,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5296 u112 112),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u57 Z3118 57),Z6362,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z628,Z4160,Z7692,Z628⟩,⟨Z1539,Z4708,Z1539,Z1539⟩,⟨Z2437,(R Z5479 u22 22),Z2437,Z2437⟩,⟨Z3257,(R (R Z6891 u70 70) u71 71),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z859 65),Z4304,(R Z7815 u104 104),(R u65 Z859 65)⟩,⟨Z1760,(R (R Z5052 u56 56) u76 76),Z1760,Z1760⟩,⟨(R (R u52 Z2669 52) u56 56),(R Z5668 u56 56),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3437,(R Z7022 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),(R Z4442 u112 112),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u37 Z1974 37),Z5154,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2856,(R Z5865 u56 56),Z2856,Z2856⟩,⟨Z3656,(R Z7160 u71 71),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7209,(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4484,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z5184,Z2117,Z2117⟩,⟨(R u121 Z2942 121),(R (R Z6070 u70 70) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4064 u22 22) u76 76),(R Z7372 u104 104),(R u65 Z437 65)⟩,⟨(R u91 Z1429 91),(R Z4622 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2320 101),(R Z5402 u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3179,Z6534,Z3179,Z3179⟩⟩,⟨⟨Z679,Z4200,Z7731,Z679⟩,⟨(R u27 Z1565 27),(R Z4913 u76 76),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2554 52),(R Z5508 u22 22),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3292,(R Z6921 u70 70),Z3292,Z3292⟩⟩,⟨⟨Z925,(R (R Z4344 u22 22) u112 112),Z925,Z925⟩,⟨(R u52 Z1821 52),(R Z5089 u22 22),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z5736 u112 112),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3519,(R Z7052 u71 71),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z7255,Z35⟩,⟨Z1344,Z4522,Z1344,Z1344⟩,⟨Z2150,Z5227,Z2150,Z2150⟩,⟨(R u121 Z2974 121),(R Z6130 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z492,(R Z4102 u76 76),Z7525,Z492⟩,⟨(R Z1498 u85 85),(R Z4654 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2376 u112 112),(R Z5437 u22 22),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3199,(R Z6571 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z710 80),Z4244,Z7758,(R u80 Z710 80)⟩,⟨Z1606,(R (R (R Z4959 u22 22) u76 76) u112 112),Z1606,Z1606⟩,⟨(R Z2591 u116 116),(R Z5583 u56 56),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3319,(R Z6957 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z964 91),Z4374,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),Z5110,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2796,(R Z5784 u56 56),Z2796,Z2796⟩,⟨Z3574,(R Z7093 u71 71),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3837,Z7282,(R u1 Z101 1)⟩,⟨(R u27 Z1377 27),Z4552,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2197 108),Z5256,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6200,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4132 u22 22),Z7552,(R u91 Z554 91)⟩,⟨(R Z1526 u22 22),Z4684,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2404,(R Z5459 u22 22),Z2404,Z2404⟩,⟨Z3233,(R Z6626 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u80 Z757 80),Z4280,Z7789,(R u80 Z757 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5005 u76 76) u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2645 u116 116),(R Z5618 u112 112),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3384,(R Z7000 u70 70),Z3384,Z3384⟩⟩,⟨⟨(R u21 Z1060 21),(R Z4408 u56 56),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1939 101),Z5132,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2833,(R (R Z5847 u56 56) u112 112),Z2833,Z2833⟩,⟨Z3619,(R (R Z7137 u71 71) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3880,Z7351,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1394,Z4588,Z1394,Z1394⟩,⟨(R (R u108 (R Z2274 u76 76) 108) u112 112),(R (R Z5320 u22 22) u112 112),(R (R u108 (R Z2274 u76 76) 108) u112 112),(R (R u108 (R Z2274 u76 76) 108) u112 112)⟩,⟨(R u121 Z3137 121),(R Z6371 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4168,Z7699,(R Z642 u5 5)⟩,⟨Z1543,(R Z4715 u56 56),Z1543,Z1543⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5488 u22 22) u112 112),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3262,(R (R Z6896 u70 70) u71 71),Z3262,Z3262⟩⟩,⟨⟨Z898,Z4312,Z7835,Z898⟩,⟨Z1765,Z5060,Z1765,Z1765⟩,⟨Z2700,(R (R Z5689 u56 56) u112 112),Z2700,Z2700⟩,⟨Z3445,(R Z7028 u70 70),Z3445,Z3445⟩⟩,⟨⟨(R u24 Z1154 24),Z4450,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5161 u56 56),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z6030 u70 70) u71 71),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3663,(R Z7165 u71 71),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,Z7214,(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4494,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2134,Z5190,Z2134,Z2134⟩,⟨Z2946,(R Z6078 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z450 65),(R Z4074 u76 76),Z7383,(R u65 Z450 65)⟩,⟨(R u21 Z1455 21),Z4630,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2332,(R Z5408 u56 56),Z2332,Z2332⟩,⟨Z3183,Z6545,Z3183,Z3183⟩⟩,⟨⟨Z689,Z4214,Z7736,Z689⟩,⟨(R u27 Z1572 27),(R Z4919 u76 76),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2561,(R Z5544 u112 112),Z2561,Z2561⟩,⟨Z3299,(R Z6926 u70 70),Z3299,Z3299⟩⟩,⟨⟨Z930,(R Z4352 u22 22),Z930,Z930⟩,⟨(R u108 Z1846 108),(R Z5093 u22 22),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2780,(R Z5748 u56 56),Z2780,Z2780⟩,⟨Z3545,(R Z7059 u71 71),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,Z7260,(R u1 Z43 1)⟩,⟨Z1350,Z4530,Z1350,Z1350⟩,⟨(R u108 Z2157 108),Z5238,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2978 121),(R (R Z6138 u71 71) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4108 u56 56) u76 76),Z7530,(R Z506 u76 76)⟩,⟨Z1503,(R (R Z4660 u56 56) u112 112),Z1503,Z1503⟩,⟨Z2380,(R Z5441 u22 22),Z2380,Z2380⟩,⟨Z3203,Z6590,Z3203,Z3203⟩⟩,⟨⟨Z724,Z4252,Z7767,Z724⟩,⟨(R u24 Z1624 24),(R Z4979 u76 76),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u52 Z2595 52),(R Z5591 u112 112),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3326,(R (R Z6984 u70 70) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z977 91),Z4384,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),Z5116,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2800,(R Z5796 u112 112),Z2800,Z2800⟩,⟨Z3589,(R (R Z7120 u71 71) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,Z7309,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1381 91),(R Z4562 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2203 108),(R Z5273 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u108 Z3090 108),Z6230,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z560 u76 76),Z4138,Z7558,(R Z560 u76 76)⟩,⟨Z1531,Z4692,Z1531,Z1531⟩,⟨Z2424,(R Z5463 u22 22),Z2424,Z2424⟩,⟨Z3239,Z6664,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z806 80),(R Z4288 u112 112),Z7796,(R u80 Z806 80)⟩,⟨Z1726,(R Z5020 u76 76),Z1726,Z1726⟩,⟨(R u52 Z2651 52),(R Z5639 u56 56),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3390,(R Z7006 u70 70),Z3390,Z3390⟩⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4416,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1960 37),Z5136,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2839,(R Z5851 u112 112),Z2839,Z2839⟩,⟨Z3635,(R Z7143 u71 71),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z317,Z3886,Z7356,Z317⟩,⟨(R u27 Z1398 27),Z4598,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2284 37),Z5334,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3144 121),Z6384,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z650,(R Z4175 u56 56),Z7704,Z650⟩,⟨Z1547,Z4722,Z1547,Z1547⟩,⟨(R u57 Z2490 57),(R (R Z5492 u22 22) u112 112),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3267,(R Z6901 u70 70),Z3267,Z3267⟩⟩,⟨⟨(R Z908 u22 22),(R Z4320 u22 22),Z7842,(R Z908 u22 22)⟩,⟨Z1787,Z5068,Z1787,Z1787⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5703 u56 56),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3454,(R Z7035 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z4458,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5171,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2917 57),(R Z6036 u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3689,Z7174,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41950 ok41950)
