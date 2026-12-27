import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32979 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3227975) (lf 129757136912476) (lf 1138823)) (node (lf 11342766245) (lf 123158725681248) (lf 11342766245) (lf 11342766245)) (node (lf 15906513101) (lf 1117015866312949856) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639781) (lf 130851279847436) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1319049) (lf 3383707) (lf 1319049) (lf 1319049)) (node (lf 6936804533563976614036) (lf 139651063988336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 846775147242684452) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 90169885884436) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738724379) (lf 837756401438113822) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860077) (lf 8265105201110486532124) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265145767599913156766) (lf 8781316786604770230280) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768189) (lf 1071946882005975076) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606218043535) (lf 810743599766863918) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557171361) (lf 123158724870188) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003056068993060733092) (lf 6936642381429482881036) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304224751841) (lf 8560172059089269456956) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 303117) (lf 3359063) (lf 303117) (lf 303117)) (node (lf 3959808045) (lf 1035944475614822484) (lf 3959808045) (lf 3959808045)) (node (lf 7449731087) (lf 1008922872280514644) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485287) (lf 738678309348737038) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516071190675) (lf 109964250251288) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564839) (lf 8486511163792654336024) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 1112516664463523908) (lf 14967070931) (lf 14967070931)) (node (lf 974951) (lf 8191291198819703324692) (lf 974951) (lf 974951))) (node (node (lf 51129237069845) (lf 1144021518340046878) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399665309) (lf 9372062967922403770396) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490641) (lf 7305649318299359805448) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345000124) (lf 13959954512) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805813401) (lf 109964250480692) (lf 10805813401) (lf 10805813401)) (node (lf 954875284611965122) (lf 900825490267832366) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9076870067985174806694) (lf 738678309214519308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326221) (lf 9445624786226239815748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92919001325703) (lf 3375461) (lf 92919001325703) (lf 92919001325703)) (node (lf 4228243471) (lf 1144031966183538774) (lf 4228243471) (lf 4228243471)) (node (lf 1008921229322191048) (lf 1117018059967430756) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084153425) (lf 107761669537806) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10268893331) (lf 107212853051420) (lf 10268893331) (lf 10268893331)) (node (lf 8120639529) (lf 837755296490553372) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 1112519965414375528) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445854497302812360888) (lf 990879889287249946) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230797) (lf 1026927928699289640) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 900818892795314216) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 108860778528776) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106334) (lf 1071978767843180638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528357437477) (lf 963877535123947578) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 1008905280094470196) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915945) (lf 8117306059743079727116) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408169) (lf 8707854102468317904964) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1216014783430770703) (lf 3359091) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1532083) (lf 1117018061242564708) (lf 1532083) (lf 1532083)) (node (lf 121510330785941) (lf 9395658764) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056439) (lf 8117261028144852451348) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929301) (lf 1026927927893983260) (lf 88520954929301) (lf 88520954929301)) (node (lf 138001394393243) (lf 9297996768450533867548) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690034775) (lf 6051171642093026263048) (lf 53332690034775) (lf 53332690034775)) (node (lf 16846119099) (lf 8781587012478017601562) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615890572) (lf 116557561364524) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325167) (lf 9150611973642008690728) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 8781650052977196253192) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889590897) (lf 108862657576996) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 11342766243) (lf 963877535526600768) (lf 11342766243) (lf 11342766243)) (node (lf 1679555) (lf 1008911877164236864) (lf 1679555) (lf 1679555)) (node (lf 16040960235) (lf 108861046964236) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 129755660517446) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 140752387571806) (lf 1204363)) (node (lf 15637749927) (lf 13422911600) (lf 15637749927) (lf 15637749927)) (node (lf 15906611405) (lf 125357748256868) (lf 15906611405) (lf 15906611405)) (node (lf 130307833233612) (lf 8707863078881247084556) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 516153) (lf 1144050657881211000) (lf 516153) (lf 516153)) (node (lf 1108003719927611542) (lf 12013830180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980582645) (lf 8117414150532183326740) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 109964250300446) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 9150593952646429409308) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 8117261021547782684680) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719085) (lf 1044938478381236284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627843104918) (lf 1008913530592428078) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197728417) (lf 1008922871206674476) (lf 141300197728417) (lf 141300197728417)) (node (lf 61029942616135) (lf 8117234002149041668108) (lf 61029942616135) (lf 61029942616135)) (node (lf 1157564759124410592) (lf 108864268189756) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 565285) (lf 3178845) (lf 565285) (lf 565285)) (node (lf 163834346553388) (lf 1135023663659057236) (lf 163834346553388) (lf 163834346553388)) (node (lf 13893165199) (lf 1008923971792142422) (lf 13893165199) (lf 13893165199)) (node (lf 1076488969238724782) (lf 999887087736700942) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525703317) (lf 1026927927625547800) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023591) (lf 9371657643955939688476) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 1153057307447263300) (lf 16846119067) (lf 16846119067)) (node (lf 2023655) (lf 129752305074196) (lf 2023655) (lf 2023655))) (node (node (lf 33537050976269) (lf 810740301231980584) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472885) (lf 1144001175226777630) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345474209) (lf 8191093033839028895752) (lf 141302345474209) (lf 141302345474209)) (node (lf 2089087) (lf 14765260892) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454621) (lf 1026927929504596020) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 7084387492795500675124) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 10738565132) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293455) (lf 8560226106682844512324) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490266249) (lf 3359079) (lf 13490266249) (lf 13490266249)) (node (lf 16040452263) (lf 123154631360608) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1144052852273938544) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 9445615749340171108366) (lf 958563) (lf 958563))) (node (node (lf 10671546515) (lf 837755301926486044) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 1008892084880769052) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 5460866824533992112136) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 90170288537626) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 1135014319756378152) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523341883) (lf 1008916278968844328) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 120955406614536) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 1153049058694135912) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905424130211) (lf 1026927929907249210) (lf 125905424130211) (lf 125905424130211)) (node (lf 128106595131529) (lf 9298023806540972556346) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 7231970430594467725324) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162411) (lf 8707908145663846449220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7600842271574514024582) (lf 3424633) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661720085) (lf 1144039659006836836) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 1153057303689166860) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056403) (lf 882793497827508244) (lf 2056403) (lf 2056403))) (node (node (lf 101715631349909) (lf 107212853608476) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227824150620029082) (lf 864776897878818844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 78074452492296) (lf 69825498701855) (lf 69825498701855)) (node (lf 68727732019293) (lf 129752707727386) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52231030431771) (lf 123158389325868) (lf 52231030431771) (lf 52231030431771)) (node (lf 1441187619047702584) (lf 837768490630152236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130307766132933) (lf 9445777875628221857800) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889525313) (lf 127554355527716) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 11745419427) (lf 1026927930309902400) (lf 11745419427) (lf 11745419427)) (node (lf 1695939) (lf 1116998268758130752) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 8781541968785162420236) (lf 16846282987) (lf 16846282987)) (node (lf 3350935) (lf 9445723866517553774662) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 140753327095916) (lf 1597587)) (node (lf 101716168319113) (lf 138551888011388) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376005711) (lf 1117019164847833190) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 9445777877827245113356) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 756688309610414104) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123072213014) (lf 8264843990133075312664) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 16577429564) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 107762072190996) (lf 16980549861) (lf 16980549861))) (node (node (lf 6862900449933387776138) (lf 1008913529518686238) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33538661785629) (lf 9150611967044938924060) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329681) (lf 882793497022201864) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653501) (lf 13154648132) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805829789) (lf 107214061568046) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933595545760) (lf 123152819290156) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407277777095) (lf 720660612170072076) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157563659344150720) (lf 129754989428796) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10134610055) (lf 3342685) (lf 10134610055) (lf 10134610055)) (node (lf 4094009357) (lf 1026938372113596502) (lf 4094009357) (lf 4094009357)) (node (lf 1513271053890756686) (lf 1117015860944175200) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202605) (lf 7674584203072756809742) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 954848893111279762) (lf 1116999920173121560) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4362543157) (lf 7822176177757792567324) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 15838576691) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515496) (lf 8707854076080038838292) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88521223397525) (lf 864783496760524840) (lf 88521223397525) (lf 88521223397525)) (node (lf 1135012671898730676) (lf 8265006123018195828766) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1153045214564941984) (lf 8117414143935113560072) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711701987074490430) (lf 15973220462) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15101075617) (lf 1116999922052169780) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520135) (lf 8265006135112823734324) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642341) (lf 1062937482385784844) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424537) (lf 120959433146436) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1171595) (lf 3309933) (lf 1171595) (lf 1171595)) (node (lf 12953444521) (lf 1135030260728823904) (lf 12953444521) (lf 12953444521)) (node (lf 8043744303020015894674) (lf 12013600776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007667) (lf 8117504219226196017166) (lf 1007667) (lf 1007667))) (node (node (lf 14429642887) (lf 109961632899100) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 6862999529118679597084) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 7674476113383164837896) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 8117414153830718210074) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572181645) (lf 98965375057964) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575611) (lf 1117002670025932840) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 130851011411976) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841377) (lf 8117414159328276348964) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125355601207458) (lf 1116994971498381370) (lf 125355601207458) (lf 125355601207458)) (node (lf 8560226109437932765320) (lf 1008908578629353530) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 8560136003903971360780) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375413) (lf 9445804930211334963268) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171593) (lf 3539321) (lf 1171593) (lf 1171593)) (node (lf 93091568025198314593337364) (lf 1117019164512288870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 1112496870032703508) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056518695862450) (lf 990879888884596756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 720660063086346376) (lf 1135014318951071772) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026805) (lf 1026930676673052700) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 720657313366704136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68726792364093) (lf 9445777885523826507802) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606352326811) (lf 9329049644) (lf 122606352326811) (lf 122606352326811)) (node (lf 1441222253865320504) (lf 1135006070465789996) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 128108474179749) (lf 7231763265011608305676) (lf 128108474179749) (lf 128108474179749)) (node (lf 70926620958785) (lf 8707854084876131860516) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503515783) (lf 1116998270033264704) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 9372062987713613070400) (lf 1794243) (lf 1794243)) (node (lf 62129722662957) (lf 8191291194421656813580) (lf 62129722662957) (lf 62129722662957)) (node (lf 3506497) (lf 9445777909713082318918) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 172041) (lf 3342673) (lf 9445804944504986124382) (lf 172041)) (node (lf 15637881001) (lf 963886881576763476) (lf 15637881001) (lf 15637881001)) (node (lf 7449731143) (lf 1144050658216755320) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 720657313769357326) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 878300893584719896) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 9150395792063801491480) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 16577495108) (lf 14967087323) (lf 14967087323)) (node (lf 16443547829) (lf 9445615752638705991700) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539877081226) (lf 1116979578335592478) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95507501207548606221221916) (lf 1116978477548830748) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1585337444088905808) (lf 1044923083607834632) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 139104664395965) (lf 1062957274937262148) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123705863954585) (lf 1144021519413788718) (lf 123705863954585) (lf 123705863954585)) (node (lf 1859779) (lf 136347495825452) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 84671790792716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178765) (lf 8707908141265799938108) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 1117010364661170262) (lf 59926403915789) (lf 59926403915789)) (node (lf 184725470445649) (lf 9372063005305799114848) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202577) (lf 7231970431693979353102) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1237015) (lf 878288799225069596) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 756690506821730332) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 1062971565098647603) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872528070710259417144) (lf 846764701211131930) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86322065875085) (lf 954870334661230632) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898681500) (lf 8486511167091189219358) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6913040483) (lf 8117450172732132589576) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 1062970469076795484) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15235080355) (lf 878307492936286266) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1035937877538422836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 7231862344203410636812) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195163) (lf 130855037943876) (lf 3195163) (lf 3195163)))) (node (node (node (lf 112160656171146) (lf 3375473) (lf 112160656171146) (lf 112160656171146)) (node (lf 12886327464) (lf 1035953267949748324) (lf 12886327464) (lf 12886327464)) (node (lf 12544308438262509879316) (lf 135800424595468) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056437) (lf 720660612706942996) (lf 2056437) (lf 2056437))) (node (node (lf 1261038683667218452) (lf 963877533110681628) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1531963) (lf 9297969746852769595420) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 8559919828922833928200) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816747) (lf 9445615755937240875034) (lf 17114816747) (lf 17114816747))) (node (node (lf 8117288054694580748428) (lf 105562444922924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325103) (lf 1008898683024703528) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304034852) (lf 8781641045777941495816) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70927023808577) (lf 107763145932836) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1368103) (lf 1144021520219095098) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 1008916280579457088) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 8191237151226128269324) (lf 1925227) (lf 1925227)) (node (lf 3506485) (lf 9445669823322025230406) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155209) (lf 3416479) (lf 1155209) (lf 1155209)) (node (lf 103915996881045) (lf 136352529055856) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 135802303807548) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 6936714443421567451156) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635262088) (lf 878294296917508126) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064504365) (lf 1144024266984898588) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 8117233999950018412552) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672121417788) (lf 11007164452) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606218076311) (lf 138547794247724) (lf 122606218076311) (lf 122606218076311)) (node (lf 141300197744829) (lf 1135009369000722476) (lf 141300197744829) (lf 141300197744829)) (node (lf 134705543946405) (lf 8559928838321111941132) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304359002305) (lf 9445795905419894161444) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10920724715757726105608) (lf 1144019867797536832) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925259) (lf 1144030867007455316) (lf 1925259) (lf 1925259)) (node (lf 13429734148749317144620) (lf 120955675049996) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227973) (lf 140751448047696) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1204359) (lf 3293511) (lf 140752253354076) (lf 1204359)) (node (lf 92919941079177) (lf 125357748936804) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738501) (lf 1135030264822464608) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590605) (lf 140746884644876) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1712265) (lf 3441023) (lf 1712265) (lf 1712265)) (node (lf 9002857885867424759972) (lf 1135043454868357240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1112492473059868708) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 8707601874500905631764) (lf 7852564565) (lf 7852564565))) (node (node (lf 1270064574955225115) (lf 864777999202385950) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 68723570860061) (lf 9371909845535072895004) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 6051225685288554807304) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067180253) (lf 882808891795603516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592719) (lf 864786795295408174) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197728441) (lf 125357748158508) (lf 141300197728441) (lf 141300197728441)) (node (lf 9003074083391570215076) (lf 7231790286609372577804) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304224751809) (lf 8707746011679214305340) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 565261) (lf 3424599) (lf 565261) (lf 565261)) (node (lf 7181131821) (lf 116561319690324) (lf 7181131821) (lf 7181131821)) (node (lf 14027448519) (lf 9150593983432754987092) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452463) (lf 936836692953399310) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 954870333587488792) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564823) (lf 1008889886931681304) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 1062957276212330564) (lf 16846151899) (lf 16846151899)) (node (lf 974935) (lf 9445669795834234535956) (lf 974935) (lf 974935))) (node (node (lf 33537051025421) (lf 92368305225768) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 9372080982320913285148) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490593) (lf 7674584199774221926408) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513899808129212) (lf 990906277968969808) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 106113677893785) (lf 954870335466537012) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026932878649893058) (lf 1008916279371497518) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 846764700271607820) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 114362363281476) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110511187370119) (lf 3391845) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449468943) (lf 1026943869671735392) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 1117019159479058534) (lf 5839167571) (lf 5839167571)) (node (lf 13577380161132323242088) (lf 8117450176030667472910) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10671562903) (lf 783712106397941788) (lf 10671562903) (lf 10671562903)) (node (lf 8120639513) (lf 864776894657429532) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 1153057309863182440) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284664) (lf 1044923084815794202) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730843) (lf 1035935127954047016) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523358271) (lf 8264952085320225423400) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 9445624753240890982408) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106302) (lf 1153043561135997022) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894308389) (lf 1008908580441292858) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 9298167918430513791028) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 8560027917512914272268) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424553) (lf 9445723865418042146884) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1216014783430770703) (lf 3252619) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466531) (lf 1117018065000661092) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 12013633548) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 9445426601454356086804) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 1035913685531148316) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001528610971) (lf 900825489059872796) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690034719) (lf 6936615357632695353352) (lf 53332690034719) (lf 53332690034719)) (node (lf 9372081034554964132026) (lf 9445669799132769419290) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 116561319460908) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1035920280788975656) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 9445732839631948070920) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590881) (lf 8191291207615796346916) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11745435815) (lf 1008911878976176192) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 9150593972437638709312) (lf 1794253) (lf 1794253)) (node (lf 15906726115) (lf 8117459182130410602508) (lf 15906726115) (lf 15906726115)) (node (lf 3359035) (lf 130855172161606) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3260747) (lf 129757942218856) (lf 1335435)) (node (lf 12416524453) (lf 13423370352) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 1117018065336205412) (lf 14832738445) (lf 14832738445)) (node (lf 138554371817676) (lf 9445732841830971326476) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 10403094675) (lf 702645114081869848) (lf 10403094675) (lf 10403094675)) (node (lf 466967) (lf 1144052853146370172) (lf 466967) (lf 466967)) (node (lf 1108007568553853078) (lf 1112510065246175268) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114405) (lf 8560136008302017871892) (lf 16712114405) (lf 16712114405))) (node (node (lf 102814874558611) (lf 954870333990141982) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738221912093) (lf 9298167905236374257692) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 8191047997842755108872) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 1062952876890751036) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627843104910) (lf 1026916381881040942) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526433) (lf 1135023662652096556) (lf 12953526433) (lf 12953526433)) (node (lf 108203214782563847118798886) (lf 8559955859918876213260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1157564759124410560) (lf 114361826410556) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 10134560903) (lf 3195229) (lf 10134560903) (lf 10134560903)) (node (lf 4094009381) (lf 1135023667417153620) (lf 4094009381) (lf 4094009381)) (node (lf 16040845519) (lf 9298185957018279116896) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696787118) (lf 1062937482520002574) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136316053) (lf 1035935126880305176) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023575) (lf 6862945485923151052828) (lf 2023575) (lf 2023575)) (node (lf 9224371956933029675162) (lf 1153057307581481030) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023639) (lf 140747421515796) (lf 2023639) (lf 2023639))) (node (node (lf 51129237020685) (lf 878300894658461736) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 8264952079822667284510) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345375905) (lf 8707601867903835865096) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023726687) (lf 14899478622) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12953329817) (lf 1035935128759353396) (lf 12953329817) (lf 12953329817)) (node (lf 179226167328839) (lf 837768494254080052) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642343) (lf 990879888347725836) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326223) (lf 8707800059272789360708) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583343) (lf 123158389456992) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 9372081032898448162936) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 108861181181966) (lf 958515) (lf 958515))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 85769423519772) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 5682227753418909384712) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849851) (lf 8117306067439661121562) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682637) (lf 1144021519011135528) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228243487) (lf 1026930677478359080) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971973) (lf 122054918258696) (lf 59930430971973) (lf 59930430971973)) (node (lf 2105473) (lf 1071986464424575084) (lf 2105473) (lf 2105473))) (node (node (lf 125906229436579) (lf 1035935129162006586) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107132035209) (lf 1035937877941076026) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 7305757406889440149516) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195179) (lf 8781695121958818873412) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597722761) (lf 3449251) (lf 9597722761) (lf 9597722761)) (node (lf 64324987297813) (lf 1144039662764933220) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1112503466699915278) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056371) (lf 891800697082265620) (lf 2056371) (lf 2056371))) (node (node (lf 101715094446217) (lf 1116978478823964700) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126003273486450842) (lf 9150449837458353291292) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 52232909938719) (lf 8559928836122088685576) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889492573) (lf 140747824168986) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10551960982613777399830) (lf 125353654517804) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705601592) (lf 864790088797028396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307766132901) (lf 8781713103371979554824) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889394241) (lf 129753378816036) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503515811) (lf 1035935129564659776) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 1135012667536048192) (lf 1794255) (lf 1794255)) (node (lf 1126030764565946594) (lf 9445624755439914237964) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3375425) (lf 8560289158177139441734) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597603) (lf 3244369) (lf 9445777921807710224476) (lf 1597603)) (node (lf 128105521160357) (lf 138551888470140) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449747535) (lf 136352864600176) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574827) (lf 8781713105571002810380) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161240211) (lf 878294296514854936) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 702645112269930520) (lf 1515699) (lf 1515699)) (node (lf 6241869907) (lf 1112497972765573188) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 8117450179329202356244) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043492070650799079562) (lf 1026907585788018718) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810925) (lf 9298185919634883772444) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010313297) (lf 936836692550746120) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224522429) (lf 990899680899203140) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 106113677910173) (lf 1116999921649516590) (lf 106113677910173) (lf 106113677910173)) (node (lf 1614019) (lf 1117015860944044076) (lf 1614019) (lf 1614019)) (node (lf 128108608413863) (lf 6936669403027247153164) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 140750105870396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3162463) (lf 11208351879) (lf 11208351879)) (node (lf 7315365933) (lf 1026938375871692886) (lf 7315365933) (lf 7315365933)) (node (lf 184724396580942) (lf 1135030259722092640) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129856946257) (lf 90169483231246) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954862087250813074) (lf 1134990678310223896) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639465) (lf 8264898035527627112476) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 15839158380) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950943288) (lf 9445723839029763080212) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223397517) (lf 878307491728326696) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808194401697948) (lf 1008916278297755678) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9445746397716005126304) (lf 8560136001704948105224) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358985967) (lf 17181180032) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8265006124671624773784) (lf 1135014320561684532) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023044231) (lf 864790092018352180) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129454227497) (lf 1071944681640542220) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473689) (lf 122058944790596) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1269899) (lf 3342701) (lf 1269899) (lf 1269899)) (node (lf 1433769) (lf 1135030264486920288) (lf 1433769) (lf 1433769)) (node (lf 1744981) (lf 16577003528) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 120955809267726) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 109964250284060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 7084360458003596869660) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 76974940848136) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 107762474844186) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 107214463729708) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575599) (lf 1144024267790204968) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280644) (lf 140746616209416) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841345) (lf 8707709969688055742500) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1026919682362613922) (lf 1116999922454822970) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1044945627757707400) (lf 9298167921729048674362) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150634525732254580904) (lf 7674728317161321299980) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391797) (lf 114362497499206) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1319055) (lf 3187075) (lf 1319055) (lf 1319055)) (node (lf 93091568007182266614972436) (lf 1135033563021803622) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098995421161226388) (lf 882803943590625306) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 999887088139354132) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278484) (lf 1144000076588236828) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738222026797) (lf 109961632677916) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 7231790284410349322248) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419804) (lf 846766900637040676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606352326807) (lf 13087146028) (lf 122606352326807) (lf 122606352326807)) (node (lf 1441222253865304120) (lf 864793387331960876) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 134706081079493) (lf 7674485122781442850828) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926084087873) (lf 8781650068370359042084) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8486285992611741450374) (lf 1116999922857476160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 9372081002112122585152) (lf 1925315) (lf 1925315)) (node (lf 68727060930605) (lf 8560226075896518934540) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 120960238452816) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 303113) (lf 3391829) (lf 8781713156148537688168) (lf 303113)) (node (lf 15637749897) (lf 1008922874092453972) (lf 15637749897) (lf 15637749897)) (node (lf 5302181903) (lf 1144052857240010876) (lf 5302181903) (lf 5302181903)) (node (lf 69826438291503) (lf 7674512145478718750734) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 878304192119652376) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023609) (lf 9371756720948718764056) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 1112510067393658948) (lf 14832853203) (lf 14832853203)) (node (lf 16443416757) (lf 8117459186528457113620) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286173) (lf 1134993976845107230) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 1134992876326748188) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212113) (lf 1062937482117349384) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104127525053) (lf 1153029267484835908) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12953329823) (lf 837768496066019380) (lf 12953329823) (lf 12953329823)) (node (lf 178127595274309) (lf 138546787516460) (lf 178127595274309) (lf 178127595274309)) (node (lf 9076870068535266394278) (lf 8117261023746805940236) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195149) (lf 108864805060676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 1117010368419266646) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085556937) (lf 9372081019704308629600) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084186217) (lf 103363622961166) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2080579607) (lf 756690508633669660) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 9150341751067296202780) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861204) (lf 1062971569863491678) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956283625) (lf 891800697484918810) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914386186389) (lf 963877533915988008) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 1008893185466564638) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 8191237149027105013768) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824415) (lf 1071977668331552860) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1017911383462019235) (lf 109963646165050) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486466154191170060422) (lf 109963243290676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 7305649320498383061004) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277083) (lf 140750642741316) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 1035953271707844708) (lf 434227) (lf 434227)) (node (lf 12544308434414017740820) (lf 1112492471449255948) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007267) (lf 6936669407425293664276) (lf 2007267) (lf 2007267))) (node (node (lf 10330428896601853558792) (lf 1008892087766876188) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094124059) (lf 7084387479601361141788) (lf 4094124059) (lf 4094124059)) (node (lf 9298154428528259072156) (lf 8707493781512778776584) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816731) (lf 8560181047596826542106) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117414157133615939732) (lf 107215269134380) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325087) (lf 9298167911833444024360) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 9445723832432693313544) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023743073) (lf 8117450188125295378468) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 3154452519) (lf 109964048818240) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 109964048597056) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 8560172032700990390284) (lf 7449976939) (lf 7449976939)) (node (lf 3522869) (lf 120959567364166) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1319053) (lf 3441021) (lf 1319053) (lf 1319053)) (node (lf 134702859460773) (lf 138547794247792) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672278) (lf 1466528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131061) (lf 7231862348601457147924) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 86870747086878) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 8265096193911231774748) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612319) (lf 8191020976244990836744) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792886373586534460) (lf 990882088713158692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014032031887) (lf 138551552344108) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575585) (lf 109964048203820) (lf 12953575585) (lf 12953575585)) (node (lf 9003074085041039229124) (lf 9445372553860781031436) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358969569) (lf 7305793462074738245692) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10920940896786378440740) (lf 1144021520621748288) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8634058124478226382986) (lf 1026943873765376096) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13429788193594314407980) (lf 122055186694156) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260741) (lf 8191345275000580702288) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 1335431) (lf 3342663) (lf 129757271130206) (lf 1335431)) (node (lf 128104447402149) (lf 126457260105830) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480325) (lf 1144037464077221984) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598604) (lf 8191345237617185357836) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1712289) (lf 3473791) (lf 1712289) (lf 1712289)) (node (lf 9002857885867424759956) (lf 1135043458626453624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 882803944261713956) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564533) (lf 7231970434992514236436) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426501156891) (lf 878307491057238046) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738221977645) (lf 8412724189696705167388) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 7231817306008113594376) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180221) (lf 12617777212) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7010483411371519295630) (lf 878307492130979886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953559201) (lf 138551887888428) (lf 12953559201) (lf 12953559201)) (node (lf 9003074085041038983332) (lf 7674512144379207122956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224555201) (lf 8781532987974186729532) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 303125) (lf 3490135) (lf 303125) (lf 303125)) (node (lf 163831125229612) (lf 1117009265149542484) (lf 163831125229612) (lf 163831125229612)) (node (lf 14966972615) (lf 9298167936022699835476) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983758) (lf 10738581518) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136283283) (lf 1008913529116033048) (lf 117110136283283) (lf 117110136283283)) (node (lf 2023615) (lf 7895918118056491204636) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 1112518863486812228) (lf 14967070875) (lf 14967070875)) (node (lf 2040055) (lf 120956211920916) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 107213658357800) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021021) (lf 963857187447603230) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474257) (lf 90169080578056) (lf 141302345474257) (lf 141302345474257)) (node (lf 9335178535360133824700) (lf 999913477223727184) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12953329821) (lf 1008913530995081268) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276696404162) (lf 1117002670428586030) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129454243941) (lf 882793497290637324) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211535) (lf 8117504248913009967172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11342651529) (lf 3424613) (lf 11342651529) (lf 11342651529)) (node (lf 11142328850567594819598) (lf 1026943873429831776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 1135043453861691504) (lf 14430150867) (lf 14430150867)) (node (lf 13577380161132323209296) (lf 8560172033800502018062) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10268893319) (lf 878297595318222876) (lf 10268893319) (lf 10268893319)) (node (lf 12953526453) (lf 109961632120860) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 1153057310265835630) (lf 121510733455517) (lf 121510733455517)) (node (lf 1121531563521933496) (lf 6936714446720102334490) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914654638229) (lf 107213658914856) (lf 103914654638229) (lf 103914654638229)) (node (lf 4228341807) (lf 900825489865179176) (lf 4228341807) (lf 4228341807)) (node (lf 15772442787) (lf 114358336749576) (lf 15772442787) (lf 15772442787)) (node (lf 9445881521099733975230) (lf 1062977066146562152) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894341157) (lf 1008913531397734458) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035269) (lf 1116991671688364084) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 8707601870102859120652) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457321) (lf 8781650085962545086532) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10671480967) (lf 3375481) (lf 10671480967) (lf 10671480967)) (node (lf 1466515) (lf 1135032459752079460) (lf 1466515) (lf 1466515)) (node (lf 134705007206597) (lf 9396215820) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023635) (lf 738678309751390228) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929289) (lf 1035935127148740636) (lf 88520954929289) (lf 88520954929289)) (node (lf 855787295844221082) (lf 7822284264148849655836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 7231763262812585050120) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 120956614574106) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 117657073008684) (lf 17044242358287) (lf 17044242358287)) (node (lf 9371810785588751483038) (lf 9150620980841263448104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 125909316706469) (lf 8707908112678497615880) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889590849) (lf 120957285662756) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11342766215) (lf 1008913531800387648) (lf 11342766215) (lf 11342766215)) (node (lf 1925325) (lf 9298167925027583557696) (lf 1925325) (lf 1925325)) (node (lf 16846266603) (lf 8560181039900245147660) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 140750776959046) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597579) (lf 3342667) (lf 140753058660456) (lf 1597579)) (node (lf 11342749833) (lf 136352864755832) (lf 11342749833) (lf 11342749833)) (node (lf 15906480269) (lf 1144039663100477540) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930598604) (lf 8707908114877520871436) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 878287699444989976) (lf 14161191059) (lf 14161191059)) (node (lf 516135) (lf 1144052856904466556) (lf 516135) (lf 516135)) (node (lf 9076798001593970114710) (lf 882808893070671932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114389) (lf 8707709960891962720276) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008776339) (lf 963877533244899358) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311917) (lf 9371954881531346681884) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690051153) (lf 8559982879317617229832) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719037) (lf 1071960076145508412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627843072142) (lf 1026927929101942830) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17248559289) (lf 1008923970718318636) (lf 17248559289) (lf 17248559289)) (node (lf 131407277777123) (lf 8707529812508821061644) (lf 131407277777123) (lf 131407277777123)) (node (lf 1157564759124213952) (lf 120958896275516) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 1144030866671910996) (lf 3020201997) (lf 3020201997)) (node (lf 16040714383) (lf 1035951067114553440) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712428351662) (lf 1153009475067576334) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136348821) (lf 83572212760600) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361316282518) (lf 7084306414808068325404) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 1153057308252569680) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 8191345242015231868948) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 837761898996252712) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905971869) (lf 900822190659158046) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564942032) (lf 7305757404690416893960) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186634747966) (lf 15570567272) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15100813465) (lf 98965375549492) (lf 15100813465) (lf 15100813465)) (node (lf 179227241070663) (lf 9297996781644673400884) (lf 179227241070663) (lf 179227241070663)) (node (lf 62129454243881) (lf 999887087602483212) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375385) (lf 8781587035567761784900) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294652502150) (lf 3178861) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040452239) (lf 1117015862219309152) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 1112466082901360648) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 8560181040999756775438) (lf 1007715) (lf 1007715))) (node (node (lf 10671546503) (lf 864776899690758172) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 1134992876326191132) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218701) (lf 720652915320127496) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615675) (lf 7231970438291049119770) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 95666840125484) (lf 121508719763613) (lf 121508719763613)) (node (lf 8523341871) (lf 1035937876733116456) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 127552476479496) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841401) (lf 7231970443788607258660) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229469349) (lf 102263910432826) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249747652) (lf 109963645943866) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425608) (lf 103363488743436) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326251) (lf 9445777908613570691140) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10805698701) (lf 3473785) (lf 10805698701) (lf 10805698701)) (node (lf 93089501971846011145191444) (lf 126456924340326) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 135800424661012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859795) (lf 936836693356052500) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349897) (lf 1116999920441557020) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998078618) (lf 954873082634993692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 8781289765007005958152) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 8191345245313766752282) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521357615255) (lf 125357412614188) (lf 88521357615255) (lf 88521357615255)) (node (lf 11806492703664705601592) (lf 109963242799148) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134705812644037) (lf 720654015100207116) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926621089889) (lf 130852890460196) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 11745419399) (lf 105562445316160) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 1144019866925006912) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 114358605185036) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 8781650087062056714310) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 873787397950750854) (lf 3260753) (lf 9445804943405474496604) (lf 873787397950750854)) (node (lf 128104447385737) (lf 139651399639166) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465167) (lf 138551887888496) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574823) (lf 9445795892225754628108) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 83572212203544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564857) (lf 8264898033328603856920) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 1112503470323793988) (lf 6241869851) (lf 6241869851)) (node (lf 16980549813) (lf 8560172037099036901396) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618172539944263818) (lf 86870747643934) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810909) (lf 1035913683719208988) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585337444088922204) (lf 10738532360) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139104664527069) (lf 999906880153960516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805829785) (lf 1135002772938129454) (lf 10805829785) (lf 10805829785)) (node (lf 1630403) (lf 1135030259721961516) (lf 1630403) (lf 1630403)) (node (lf 131407143526599) (lf 7231817308207136849932) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 8560280145480326545468) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 1035945575126450262) (lf 7315234829) (lf 7315234829)) (node (lf 184725470322766) (lf 1144037459111051360) (lf 184725470322766) (lf 184725470322766)) (node (lf 70926084202601) (lf 8117306060842591354894) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 954862087519248530) (lf 1135014318682636312) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825639449) (lf 8412471988117571960860) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 1153057309057876060) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710259515448) (lf 8781713109969049321492) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914654638235) (lf 109962438205480) (lf 103914654638235) (lf 103914654638235)) (node (lf 1135012671898730652) (lf 109961766895646) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564843680) (lf 7674728314962298044424) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358985951) (lf 999920074293493852) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11208532131) (lf 1144021519816441908) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093634) (lf 9298023803242437673012) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500738601) (lf 1153009474933358604) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490073) (lf 127556503011396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 1581231) (lf 1144037459983581280) (lf 1581231) (lf 1581231)) (node (lf 51132995510293) (lf 1112516660436992008) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 129751902421006) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330428896601853558792) (lf 954848892238331932) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 8264952078723155656732) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 8117197971152999383048) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599003) (lf 8560172040397571784730) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 102263909990444) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304280612) (lf 8191345235418162102280) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808625) (lf 7305793448880598712356) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 125356406513826) (lf 1135009370007896122) (lf 125356406513826) (lf 125356406513826)) (node (lf 1044949476249747592) (lf 9298185936127558189114) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129196200) (lf 107761535320076) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424565) (lf 8191291226307494019142) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1712271) (lf 3219847) (lf 1712271) (lf 1712271)) (node (lf 103916265447589) (lf 1144040762276560998) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 1112496870435356698) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389599349) (lf 1044923084413141012) (lf 8389599349) (lf 8389599349))) (node (node (lf 828746454143238280) (lf 1144021518205829148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026781) (lf 1117002669220626460) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025162911) (lf 7674512142180183867400) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658419772) (lf 882795697656070180) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122608365609119) (lf 136348770959404) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575613) (lf 109963645501484) (lf 12953575613) (lf 12953575613)) (node (lf 134706081079461) (lf 78074720927756) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002361) (lf 8707908128071660404772) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1384489) (lf 1135012668542779456) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 1008922878186094676) (lf 1925339) (lf 1925339)) (node (lf 68726792429613) (lf 8781587004781436207116) (lf 68726792429613) (lf 68726792429613)) (node (lf 3547567) (lf 122059750096976) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 565257) (lf 3490133) (lf 9445804952201567518828) (lf 565257)) (node (lf 128105521160329) (lf 1008922877850550356) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 81373390077966) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801155093) (lf 878307490654584856) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 7822284261949826400280) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 1112511166905303108) (lf 16846135515) (lf 16846135515)) (node (lf 991351) (lf 114359142055956) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 1135014319085289502) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187741) (lf 1144000075715706908) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 6936714436824497684488) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131228) (lf 13288865862) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100813471) (lf 878304193998700596) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 139646433361964) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076843046387410583718) (lf 8191048000041778364428) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260685) (lf 8560181070686570725444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1135024763170685014) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1035953266137808996) (lf 14027432137) (lf 14027432137)) (node (lf 62129722695761) (lf 8117414147233648443406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838675991) (lf 878294296783290396) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 9297915703657241051164) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669852) (lf 1112519964743286878) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303956185273) (lf 936836693758705690) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 1008913530189774888) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592315) (lf 109962437427240) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 8560172030501967134728) (lf 15772459235) (lf 15772459235)) (node (lf 140204578824383) (lf 1153042461624369244) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1351717) (lf 109964250529850) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1144024268595511348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659625) (lf 7674584201973245181964) (lf 128108608659625) (lf 128108608659625)) (node (lf 3440927) (lf 8191345268403510935620) (lf 3440927) (lf 3440927)))) (node (node (node (lf 148439304486927) (lf 3457393) (lf 148439304486927) (lf 148439304486927)) (node (lf 483379) (lf 125353654616164) (lf 483379) (lf 483379)) (node (lf 12544308438262509764628) (lf 882803942651101196) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007251) (lf 7231817312605183361044) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218440) (lf 1008913529384468508) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 94905178124558541550665754) (lf 900822190524940316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 9445363544462503018504) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816699) (lf 114359544709146) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414157133615939724) (lf 13422911532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 8486529186987256873000) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425541) (lf 8560289124092278980616) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023743041) (lf 8707745998485074772004) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6912548903) (lf 109964250579008) (lf 6912548903) (lf 6912548903)) (node (lf 181426532859982) (lf 1144024269400817728) (lf 181426532859982) (lf 181426532859982)) (node (lf 893035) (lf 8707745985290935238668) (lf 893035) (lf 893035)) (node (lf 3359031) (lf 122059079008326) (lf 3359031) (lf 3359031)))) (node (node (node (lf 14027071629) (lf 3539325) (lf 14027071629) (lf 14027071629)) (node (lf 134702859460757) (lf 138551552344176) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104419007622332438) (lf 2023584) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 7305649324896429572116) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 783713205909569566) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860085) (lf 8412670146501176623132) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 8559955857719852957704) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 999889287967916068) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606218076303) (lf 139647305891884) (lf 122606218076303) (lf 122606218076303)) (node (lf 17248559295) (lf 1008911876090232876) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041039229092) (lf 5682263784414951669772) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358969537) (lf 107764756545596) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10920940896786378440712) (lf 116561655914580) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14027432133) (lf 1035951073020133472) (lf 14027432133) (lf 14027432133)) (node (lf 13429788191944845590572) (lf 127552744914956) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162439) (lf 8781650092559614853200) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1597575) (lf 3162443) (lf 130856782774366) (lf 1597575)) (node (lf 11342766217) (lf 126457260564582) (lf 11342766217) (lf 11342766217)) (node (lf 13758931085) (lf 1035953272043389028) (lf 13758931085) (lf 13758931085)) (node (lf 138554371817700) (lf 9445723834631716569100) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936836692953890952) (lf 3506559) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 9002839869819446395028) (lf 1144050654123114616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1112496871106445348) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852433461) (lf 103364025614356) (lf 7852433461) (lf 7852433461))) (node (node (lf 1270064576834273307) (lf 109961767116830) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 35738221977629) (lf 1008892085954936860) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918370892693662) (lf 84671522357256) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067049149) (lf 990895282852692028) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8191075032088930599054) (lf 109964250431534) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17248559293) (lf 139651399532588) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 9445615774628938547260) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 565269) (lf 3539287) (lf 565269) (lf 565269)) (node (lf 163834346455084) (lf 1117009268907638868) (lf 163834346455084) (lf 163834346455084)) (node (lf 16040714439) (lf 9298185950421209350228) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983726) (lf 990879888481943566) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339658901) (lf 1026904287253135384) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368215) (lf 8264852999531353325596) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 1112519962998456388) (lf 14698569883) (lf 14698569883)) (node (lf 2089207) (lf 122055723565076) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569883) (lf 878297596123529256) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138589) (lf 1008893184392396830) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709890896033) (lf 8117306057544056471560) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872510601273245884) (lf 1153035864554602576) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15100813469) (lf 1026919680415924276) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276964839618) (lf 1008901981559586862) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500755045) (lf 936836692819181580) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244303) (lf 8191291225207982391364) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490135177) (lf 3457381) (lf 13490135177) (lf 13490135177)) (node (lf 11745419407) (lf 1035951072684589152) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 1144050653250650224) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 8707745986390446866446) (lf 1007733) (lf 1007733))) (node (node (lf 14429659287) (lf 878300893853155356) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 954848888547016732) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 5239505895649074839560) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315186360) (lf 7231862351899992031258) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506840682645) (lf 1116999921246863400) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341791) (lf 8265006128515753967656) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 9445669789237164769288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881518900173848766) (lf 1071984265401319528) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517145063587) (lf 1026922978950807610) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912455598217) (lf 864793390553235514) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 9445471633052583362572) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522857) (lf 9445732872617296904260) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11745353871) (lf 3408249) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 1135032463510175844) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 16577036300) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056419) (lf 846764700808478740) (lf 2056419) (lf 2056419))) (node (node (lf 88520954912905) (lf 85771236016156) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004373065261234) (lf 8265006121918684200988) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690001951) (lf 7674485120582419595272) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889607277) (lf 127553684439066) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 52228882915343) (lf 123154631229484) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581121) (lf 1116985074618597416) (lf 1581121) (lf 1581121)) (node (lf 134706081112293) (lf 8781695088973470040072) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889525345) (lf 122056797306916) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 15503532199) (lf 1026926277485690944) (lf 15503532199) (lf 15503532199)) (node (lf 1679499) (lf 9371954901322555981888) (lf 1679499) (lf 1679499)) (node (lf 16040943843) (lf 8707754992490189996044) (lf 16040943843) (lf 16040943843)) (node (lf 3178813) (lf 8560280150977884684358) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 130857722298476) (lf 1335443)) (node (lf 15637749925) (lf 136352865214584) (lf 15637749925) (lf 15637749925)) (node (lf 5436465223) (lf 126457259884646) (lf 5436465223) (lf 5436465223)) (node (lf 138554371768524) (lf 8781695091172493295628) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10403111059) (lf 711652313336627224) (lf 10403111059) (lf 10403111059)) (node (lf 516119) (lf 7084252369413516525592) (lf 516119) (lf 516119)) (node (lf 1794139) (lf 1112496872717058108) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 7674728321559367811092) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073901723) (lf 1008893187278503966) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311901) (lf 1026906484464451612) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329693) (lf 8707556831907562078216) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653533) (lf 936856485370658884) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140077751713934) (lf 1035935128356700206) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559265) (lf 1144031961552699436) (lf 17248559265) (lf 17248559265)) (node (lf 128108608643271) (lf 9445399575458545303564) (lf 128108608643271) (lf 128108608643271)) (node (lf 1157564758855778496) (lf 122058407919676) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13355786375) (lf 3293533) (lf 13355786375) (lf 13355786375)) (node (lf 7315234853) (lf 1008923977362178134) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 9298194964217533874272) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 7231862345302922264590) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 810733705035423890) (lf 107212585173016) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1515577) (lf 900812294920142876) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 16577790056) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621024313) (lf 8560280123490093989908) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 51131384569869) (lf 878304193193394216) (lf 51131384569869) (lf 51131384569869)) (node (lf 864795044787683484) (lf 900825489194090526) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1013431976714698912) (lf 103363220307976) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 115457138711704186634616894) (lf 15839002732) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454617) (lf 107214464221236) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023060679) (lf 7822284277342989189172) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 1044923083876270092) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408153) (lf 9445669822222513602628) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155211) (lf 3195245) (lf 1155211) (lf 1155211)) (node (lf 1071961176664227982) (lf 1117015865977405536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 1112473779482869768) (lf 14698569875) (lf 14698569875)) (node (lf 1007699) (lf 114358739402766) (lf 1007699) (lf 1007699))) (node (node (lf 14429708439) (lf 878307490923020316) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 900815593455075356) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 7231754255613330292744) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833403) (lf 103364428267546) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386137229) (lf 107214061027372) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341855) (lf 109962437984296) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 129751499767816) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841393) (lf 103365099356196) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 98967322140834) (lf 107214866874426) (lf 98967322140834) (lf 98967322140834)) (node (lf 936859236700815496) (lf 1144024268998164538) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117020816129425576) (lf 8117414146134136815628) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440943) (lf 8781713136357328388164) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1171597) (lf 3506553) (lf 1171597) (lf 1171597)) (node (lf 93091568025198314593337380) (lf 1117019160754192486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 882803943187972116) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1728691) (lf 10738630676) (lf 1728691) (lf 1728691))) (node (node (lf 6789122479188201341064) (lf 1134992877333479452) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 1008916278163537948) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 5682263782215928414216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889361469) (lf 9445723842328297963546) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 105014166282395) (lf 126456924258348) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441222253865320508) (lf 1008905279020367916) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 134705812644005) (lf 6936615359831718608908) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926621089857) (lf 8191345250811324891172) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15503581351) (lf 107215269527616) (lf 15503581351) (lf 15503581351)) (node (lf 1695883) (lf 9298276011418640646208) (lf 1695883) (lf 1695883)) (node (lf 68727060930661) (lf 8117504218126684389388) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 9445732873716808532038) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 106505) (lf 3293521) (lf 9445777922907221852254) (lf 106505)) (node (lf 12416524425) (lf 139651400097918) (lf 12416524425) (lf 12416524425)) (node (lf 6375989319) (lf 139651399532656) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 9445804899425009385484) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 107212584615960) (lf 1220629) (lf 1220629)) (node (lf 1515687) (lf 7084360455804573614104) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 13154803780) (lf 6376087579) (lf 6376087579)) (node (lf 16443547861) (lf 8707745989688981749780) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618171440365453450) (lf 107212987826206) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 9150620974244193681436) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585337444088922192) (lf 999887087334047752) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 139104664527037) (lf 1044942876427747396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677910169) (lf 1135014320159031342) (lf 106113677910169) (lf 106113677910169)) (node (lf 1728707) (lf 1144037459110920236) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 7674539165976971395084) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 8781641074365243818044) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3342687) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 117660831318102) (lf 59927477723173) (lf 59927477723173)) (node (lf 1513271053890756686) (lf 9298276029010826690656) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913489) (lf 8191093037137563779086) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087519273109) (lf 711654512359882780) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120639541) (lf 8486258964412544385052) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 1112516666208354398) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872496543863466164280) (lf 738678310154043418) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506840682651) (lf 109964250382376) (lf 121506840682651) (lf 121506840682651)) (node (lf 1135011022429913244) (lf 1144024267119116318) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1153045214430625952) (lf 107761266884616) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358887647) (lf 1044956070567280732) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15235063971) (lf 864793392365174842) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 1008916279774150708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 6936714439023520940044) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162395) (lf 129755526299716) (lf 3162395) (lf 3162395)))) (node (node (node (lf 147337511141389) (lf 3309935) (lf 147337511141389) (lf 147337511141389)) (node (lf 1581225) (lf 1144037463741677664) (lf 1581225) (lf 1581225)) (node (lf 12544308438262509879364) (lf 1112518859460280328) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023669) (lf 8781650056275731136526) (lf 2023669) (lf 2023669))) (node (node (lf 1261021641035644936) (lf 954870333855924252) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9150449853405299277976) (lf 810733702350274588) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344028) (lf 8190984947447971807240) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980598971) (lf 8707745992987516633114) (lf 16980598971) (lf 16980598971))) (node (node (lf 6936696433977169445004) (lf 107214866432044) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114341567) (lf 9298113868637915480104) (lf 17114341567) (lf 17114341567)) (node (lf 107598382910851810972958756) (lf 8707854069482969071624) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023808609) (lf 7674728330355460833316) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125356406538405) (lf 1135014320964337722) (lf 125356406538405) (lf 125356406538405)) (node (lf 1044949476249731208) (lf 1135009369001164858) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020815994978472) (lf 8117450174931155845132) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3473717) (lf 8781587036667273412678) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10805682313) (lf 3391869) (lf 10805682313) (lf 10805682313)) (node (lf 101716973625493) (lf 136348770959472) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653250196) (lf 135800693194788) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131109) (lf 1062937482922655764) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635278472) (lf 756691608145297438) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311931) (lf 1135017067730141212) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 81372987424776) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658288700) (lf 936838893184614436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421577519247) (lf 136352529055788) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691421857) (lf 102262098051116) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497435301) (lf 8190993956846249820172) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002337) (lf 8781713118765142343716) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 57727112241161) (lf 1135014321366990912) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794187) (lf 1135023667752697940) (lf 1794187) (lf 1794187)) (node (lf 13429788193594314408036) (lf 9445669791436188024844) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 129756331606096) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 172045) (lf 3539285) (lf 172045) (lf 172045)) (node (lf 8560118005452542083208) (lf 1026937272601968724) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989263) (lf 8486511196778003169364) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567638062) (lf 84671925010446) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801187861) (lf 109961364463640) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466519) (lf 1144024266716463128) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 1044942877702815812) (lf 14832853147) (lf 14832853147)) (node (lf 1040503) (lf 8117504222524730900500) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025429) (lf 1144001176099864606) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472891) (lf 9298275991627431346204) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212065) (lf 7231862342004387381256) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513900345131196) (lf 1044943975939375174) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123708011454623) (lf 878307492533633076) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 1144050653250650156) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 9445426597056309575692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 8707755023276515573828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10268778631) (lf 3514795) (lf 10268778631) (lf 10268778631)) (node (lf 3154436111) (lf 1135024766928781398) (lf 3154436111) (lf 3154436111)) (node (lf 15101206729) (lf 9150621013826612281444) (lf 15101206729) (lf 15101206729)) (node (lf 70926084186193) (lf 7674728318260832927758) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838725143) (lf 85771235459100) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 810733698323677212) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 1153057309192093790) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284712) (lf 10738679834) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386186381) (lf 1026913083346157608) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 7084360464600666636328) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 9445615746041636225032) (lf 15369789603) (lf 15369789603)) (node (lf 140203773386943) (lf 1062971568588423262) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29140078370853) (lf 954870335869190202) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 8486511179185817124916) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 90169349013516) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375401) (lf 8560280149878373056580) (lf 3375401) (lf 3375401)))) (node (node (node (lf 148439304617999) (lf 3482023) (lf 148439304617999) (lf 148439304617999)) (node (lf 1482931) (lf 125357412712548) (lf 1482931) (lf 1482931)) (node (lf 121510330785989) (lf 1112496869495832588) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007219) (lf 84672327663636) (lf 2007219) (lf 2007219))) (node (node (lf 1261038683667202056) (lf 1026906486276390940) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 105016045559963) (lf 8264979100320919928860) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 720654014831771656) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8117504225823265783834) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414155484147122316) (lf 13423370284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 1026913081534218280) (lf 12819226783) (lf 12819226783)) (node (lf 128108474425509) (lf 8707863076682223829000) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023611969) (lf 8781532974780047196196) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912598055) (lf 954870336271843392) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 8486511185782886891584) (lf 1695949) (lf 1695949)) (node (lf 909419) (lf 9445615748240659480588) (lf 909419) (lf 909419)) (node (lf 3424567) (lf 127556637229126) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1712269) (lf 3359103) (lf 1712269) (lf 1712269)) (node (lf 134702322458773) (lf 139647305891952) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631495) (lf 135804451291228) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 7674584206371291693076) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029859676187) (lf 878300893987373086) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064438813) (lf 9298113862040845713436) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 8707529810309797806088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768221) (lf 1062939682751217700) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122608365592731) (lf 139651063988268) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953559225) (lf 1135012667535654956) (lf 12953559225) (lf 12953559225)) (node (lf 8707908163813707907236) (lf 720657313635139596) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304358772929) (lf 8117450201319434911804) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10920940896786378424328) (lf 117661167542358) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14832771277) (lf 123158725001312) (lf 14832771277) (lf 14832771277)) (node (lf 13429788193594314358828) (lf 129751768203276) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211591) (lf 122060555403356) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p32979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac35384fea2971644314514981620c9c05947bb90aa1eea082c2db0209451e39b8504a28b1c043868670a28700bc1e083b8a08b1bc411d812f0bf6411402b482f90a220ba8a0c3e107ce20c6132826300290f6640c883108660f6425e513f8012103402c421d843a03ac026513d8806119c1d0513b83ba407a428c83510a1141e20380588a07141c1f58502a273032c24350af8d4e0d7485747458d4e1d12877c6cb0d3e1d3c30c872ca127097c05382c905090b96029826105c927e684990ef13ea1d344fc50ef8eb21d945454a77a1de27c4541876914ed413611f904ca26f0a6414a818ea26b147c26c480d901a0f72172c35b05c91b0e35286c2a267255407e88faa0e31a94838513184862532878c8c3117e0884464487fa1e221fa897c875109d44b63a5905108ed2a1e3ae8a86a0a31a948284a878ede2a1a895d0b104e144a616a9050a24f1d343b08a7ea24b2a1c3a78a7685bb097407e82dca247097416e512180a6014488fc299052a061248fc33d068624043ed891ea23b1fac440c88110fd446e35282d30d81040e24b816702051fde43a87f6a0e3172c83851199002218c3d34833906621cc40747f38fe61fd443e47d590d61f5288bc09d04e11f8e44087e2a21f443c4be5115839a0cba889c1251cb9444602983232101443e4ac875912e944360f3859ca217073430451098fda0da2883c8eb0eaa23ca882c55b0ce1440e05f844308f944068658270a1531a9416990a88f2f1e5c13850df8d4a171c36050cd8d4a42a2526ca77150e1d6c52650998d3a0adc8664a558cd21c82524c3610c51278e4f18a4914ee1dc44f649e3a13229543b689e294ab1dbc3b88a4888ef295423b50dba1be1db43ab8a7e90431a7433c90410d6e43c44104a55a1b62952745c12f1d1543fe0968d9aa1fb074414350e98ec225c23edc35d21d11e563ca87da84e3096c13850fb8d4e1b443a0481b90f2206a87cc8cd0ede239a85dc09700a6013c85d50f7a1ba036a853c4cf0352429a87ac25f06520b1434a8284a14f014c02790a6a1e716dc50450f191022192877d0ef0eca1d844f650ef94f61dbc4fa50d585821a7486a50eda1a607f23e2c85f0f8943ae029805109ee061a874c05304c21b7417650e791de1d844734a3d817a02ec51e90971235439604f84b501fa398252ac9f90ee22952871c7ef10d321ac43450e18d221c8286fca490eaa295286ec79310dd436e3ab875913c5436602990b784c242da86bc6d10e3d43560fe86b721a71f1442f886ca1a3097c1628284a19f0ca44ac877112cd433635b826f21971f4c433418b92ce1d8c4bc4187830e0a8c0c550bba17604ac864c1211b21431e333871ca12f0d8c84b50c59cb6049474450c38d2a1c82860c6950da21c8285fc7950fe542f608e8e04a177014c0278dab1ce2047476050b98a7615ea3d8c86b0f6142de1a882e4a12f014c02880cf212d42d6352868b21660a5c36048618d4a1a3c16586c08f2f1ebc06c46558f2e218432a47af8fa61eba859c53b0b3942c63f687d390f21f4a857c6dd0e891f763cb87dd052142b63f787c390d61f0a424c881109142ae3d8886b0fdd42a634486c090bb217c42e50a786560572852c66b05591ece15f81fd01ba1f1442f87b2a1471b4433850a180a2013c0d58086a13f1a64143509d8fd60da284dc6a706c21d143a3866b04920ab284cc9f10ee629323dac1251ce11e4e3c987b4a12f13f40c7503b84c240ea84ac2610d4e1b74338495192a207040df89a692a325ac0e189508507097c141428784be0a1a849ca83150e1d4c4f8503b8dba40ea848c84911021efa847c2350bba17ea846c8811041422e3688742a113031c07a5087836a07ca842c44508e5420e24f81128e4f0984173866105590a0612f82808e471c9c32c8722a103098436b82ea967f0af415b8b3ea0ff1aac0638445090d41f6352868b20cd41ee13082e4a0c31a4c392504d867e311e1b88291209a1faa622c6a520c1161635481eb0a86166a2bfc6590cd211c207cc57f0cb61612078c0f9053203c261acbe7186a1dbc61c4be997d231143a98c46a0f3051c23384d4a0ef1dfc1ab8744a0eb0b340cb80f68ff30e341be82ac8f9f218c3fc46c7859e1b1a122c24505221f3c43587de87730e541dc50738d4a41c616986c688ef2a1c526875f13e111be237865d08ed41be32c866908d941b6168906b818e03da834c1e70b3d419e16986c4a0cb02ac239506385aa1b1a830c2d50d89417e0f7853b0b35417634586be8f9321cc3e4505b858a0e4282cc8551059415e2f083faa0ab128433847cb90ea1f2a823d0470f95414e25283faa0a31a2436147fd90e61ff2827c2910fa2413644087dca0971f244398798a07f0d8c368903e8f4721cc3d140e581ca0ab23dbc8730f6d41263dc904790ea1e92822c851106a1e7a821c7f1107b20fc41e5041888611ea81fc6a709ee1ddc3a2503d8d52079c156503b86ba0bb281cc35d0dba0ba281bc1c9002940d620383a2a0670d041b85031859a40be0d580f698871a9c3118b6783de16825b2cb67188616cc5b24b678b4a16a45b3502d8b4a304a815c1e70b3540a60f385c3075e1672813c5a50a721552812c2b104b60714182826ea047031c243420984320824156502185620bc41b5501f8a72162a358c69d0d612a6615882bb1531) (ReplayFast.packedGroup 6 0x486a91ac20d009948ce01c82aca4630d6c173522f87324792916c4090e2a11a426d522b8bc2414e0299052a4530d6c4225227a3de19c2912c577238d488e2bb9156a4430f0423380b1016a030c90fc2c901ed085e2138216a43b103402c521b8bc2421a90cc68f23e1485e20285691dd9485620f816700c1484e057869b0161484629484d8a41f1794906c5e30ce1482e05780b124131a6c1415207823a040a902c1cf03a215d41425203875a08f42c38628a40308b48d5c5df235547fe7fe86710bca0fea8fec5df0fbd47ee2ef8806a3f30e4c20283faa3ef19b424351f5a16618a28ebc40523ad03a62f080e8a3bf107c8ef51f3836e163c2a351f185961b0a8f7c08d08a147b600781d0a3d70eb488c91a2a3d310142b08573073a3ff426d860107f5479e2538670a3cb10243028f7f8e2a1c0c7fe8f7f0ce1478e0e8800f016147861ac8844a3bf059c02e51dd8e1219c28edc4090e1e18128ecc4050782475e2bb8eeca3ab15dc1d351d386ba1b743a451058ace44128e8c53b0b35473e3ba8720a39b1084121805ea3970f7c1f68608a393111424351c78bc21822072c0ed01c9471624180d2a38715ac30451c18d261c828dfc4050ad218228aec5510bfa457411351bd8e6e13fa8ddc6e105d1033606480cd002946e60b7811705ce2114334865908e6136a8dbc69708e946d62c883b4a0a710ac82951b38d2e15f28d8c02f00293f561fa8fd4a35f41fc1db47cd8f9a203289dc1b7227546b60989160a357090c11351a9836a00528d3c4630ce10f6e1ed84bea24b04c489251a58aca15e43385169894a3f528b2c7370f19200e2c483ac8c3b0eb430e8835100545860458112a2af100c23383a6a2a705cc156514b877e44f2074c4272295038607080e90559451e21383b6a277157c2c68546a24f10a401a8068a24b022c0585103808e0eda84cc6dd06ba0b9a10bc5910771081e1038217055941962018eeca08310ac8b4502d881e10d2810c67b2131407e2f491569fdb10ac8b24fd58856451a43cd127224921de351910290eb1a8489d47b5823a1ed2439c69b20c921ae350901e8b171a842c5447b8d4611ea431c6a320811ad634e86b48d731a7435c46b38d3a1aca35bc69d0d6d11f6351847c8e5f1a7c39747318d3e1cc2396c69f0e59217e2d3902c84db096c136426f84b609ba139c25b04e5211e19e9020908b09848b0483f9faa103c7f647f58856454a3e3c7f50f8d0a4643582908fd321ac42247cd8fd21f323d5c7e90f55201e43a8806904b20fc412481d907e2072421c85f108d202e43c8876901321e4421480190c620023efc8730fbd0f7640583dc900f20241ee47df900e0f72148c7df0521468e20d805ea2531a948944507809e141a877c34d21dd4436354910ca273113489c508b8d4e422a86fc2d321bd42d62dc90b4a1671aa485950778d4e41da841c05321052cfe1608b3ea0c71a94831505d8d4a4172363c6a50d8d419e3529066a0bf1aa482f50698d5241a208ac053022904460298110822f014c08b411980a604621dec39507790ed61ca83b480d3014403447418d4e1d0254cc2bd15310bb613082ec85d7098417547498d4e1d223a1c6a70e85044e029811288a30e5c2284059809e0162362c6a50d891b0635286c08d7f1a9435f43a187260e823a3c6a70e8d02561328094850b097c142459d8d5216725b3c6a916cd168635485a08b331aa42cc50258d0a4092815c6a92055166e354859a8b3f1aa42cf43bb872a0eea1dbc395076d151e1cc8546874f0e4c1d343a587260e920ddc263037540a63559028a0471aac81144858d561212246c6ab0919121e355848689171aac245519b8726466a89ec3932279247e1a0891ea0fb171c83e5035872640d28d0c59703e5467e15680e9233b09dc057519b880611942bc83a6a10f109c1fd4ffd893a3ff242bc3df07d61352123c247210d20d641a8856a33315742b68670a32f100c1d1c39307aa0e8a8cac42d049a18a28c9c02b005a0ab28c8c42b0932147c2805091a12207ea8c7c6f1097d463610982aca31705dc1564ffd893619c27eacfd5082e10647fe4ebd9b4e048c75e47e185221fd43f047b990ea1ee28c4c00f016540e61e785d09f0f368c75ccf07024a3ae23cdc8750f353dfe1cb83fa9ddb0e4c1d148559efe1bac7c3482d84c240e23fdc82d10aa1fea6ceceed1c0a049c6ce4eed824604bc77651878db61d128c2c6f10bf50ba6130835b05d136468c2812f024e36428c2cdab02463b028c1c26105d1212e435884aa3031114338517f8272022c05a4ee385b63b8a8bec00503a145ee25e9179905620428bbc439109f213c43a8810a2e7100c8b943c587fa0f142205173872645cc269517588ca117c8b55075818641d28b9c46508be45ba41dc8691075208e435882285cf0984173517185aa0ab289ac4992269041643a87b9020945be8b583faa2db41ec371516b8bd2179c3384fd784ee0ab27eacfed1fae10747ea4fed882610447f651698932454c86b8504a2cf00441fd51478a46451a8b2c7370c55458e45c819b119d41e62019078a2c31b5c173515f873219c28aec7c91099456e07582ac8f431fa43d051598246015a8abc7330c5520ae43a882a89131aac244515389321cdc8a951558932454e28e8504a2a3014c0459082a29f1aac3538508a29b)) (q (ReplayFast.packedGroup 6 0x1a446c680191a9e020499f8f189b1b009c0364baf8c8210e2598c047034203c2595c1ab008e03c23cac079079d01b603686910e2a008c9aa44cd8246040a036c7150d261a44036935708164d4c1d38e9680db1c545d793591b1a37fc5d786930d2a02dc0ca81ab099a4ce438a8719095a4b9c03e917f00da12643ca8ff70a2240123cac6950f2a2cac98e8ee896572cc459583071f21363603d8d8ca6b3051c0a58d8ca6af36348ab8ddca6ab3aa49a9d1571f6d4d4616d8ee8a69f46240ea534d83f64d0e86986b6903f011c07b47958d2a1a4c34886890ce619745848b0515f62b5415b90231602110c22c881f10361e5443382730a9e4b82843c1bf1eb92ebe38a8f2e95cb0b9c08b4a97902a10ca547cae5151e026c54b44cd899e1a4c34a9343016e133438a86911d520e9c0138fb6952f02645d74a8f952e2a3a54ec395210d2a5e54b809f15394d0e38a9342a69700d421483b6a36b109c8da5349859a0e429a3c0c709114d16151829501ed4d0e0d68f2ea2cf459c08b5341a19609ca918c1172462044a99fc403074d4cf620d83aa95cb2a3c569809d15c94cee20a8432a6731c543859010a66f1c6c38c857aa66b19e435a533389921a4c38e533189ee0d8c3a3532f8816055402c528389124a0c243532d836a0fc41fb802d00294c668d283a69f330c2c18882ff17512da65b48b51157e0bc45614b5196d20bd417d8b6a969b4c645a885ab16993a3611a82311f312cb60b382db16592dce11a8e8c96d32b045b4830716e53b6e0a6833496f33b6c5bf8b7105e22de276dcedb16e60bf45b54edb85ee0c245b44e4d817e20826e1c0ab1b85031672681671db5030606280c100294cae20a805ea653203c21a47b78aa215346ed41038f6e040a993c79b102210d2992c2c3013a192a991c0cb00294c862ca83bc9b871a6c14346519b861544706434d91021a7c1a692ef0ca21f7241cc88110714c7e20a8060a63b40140b38e54a637105421a52658cf6499243ec79510f92c562d78b14a63316dc2d68c10a62f1aa43538624a62b00dc1dc53138b7e1b1290ad21526234124081530f8b7642ca93dc0b70162097c93d4b4b96964c3c60485b518254c3e2d985b718152d2e5a78b510b622d2a986c5db08261f7a985c1630a014c261c481b289bb1244208880689af135c1f184dc85d31b5c1745307826e420a3fdc7fb098146e68dc8112a60b203c21942298bba08a23d7c2730f5e036a981c6590d85183e2e590668c0f181c1f2860ea60307bc2cd52ff8da24bf62799076a5f706dc1ab874304aa095c314853b03a120c6252811483d3005441881e905594be633c86b525ef21c485f9032a15b42b41b852f581760372979c6d30daa0fea978c2d501ed4bbe1a6872ca5db00140ea52eb878600bc10b52e98726100c1fd52e78816052c26a52e58f1e1e343449066a5c71b443bb871ca5c319ec35b518386a2460a0d4c1a9064e0e4296fc6cb0e594b7633f82bb0612445a96dcf130dd63c6286ecf451e921bac79b464b8cf2036486e86b483ef1a7435a86b901ba192c0fb87dca5b30d0c1b652d786820db296ac6570cca11ca969c32d21254ad633c875925690ba608482e8a5a31d9415e92b5a56a1ad2967c415086a4b3694a805ea597178430552c98da21d1224bc167092e203402e52c7893210ac1fd52c5882618dc21a52c3900618dc946902ca583144c31c8430a57f1764372860aa57b114490752bb9096208c2c5865308f548be2f0922f07f54ae63e287d6a4bf497c8b0480983f620242aa52b787ea1822404c8090f814ad6871836aa56714748de52b182a201628d3c46b234d4ab62b492aca55f15c410783a703ae02b402c52ad80b20e9c268860ea5534aa4955c07b1e0946f621591bca5534a9c69752678f96177411a8807091e499c08b41018f961e6c2ee8235100e015c0808228a54f005c6e652a5826205c48b052a3a41a4a8635285cea41b183c30486d324194a7e2b49156a53b0fd4302529b9d9e047474352998bca178c232845f0ce14a5e2f091bea52710549498432a52b1eac40c5293901e1e8c02e51978aee465a948c84502314a3e2538450a51b2004409528ba3de45aa944c495100d4a1e1ca853f0a7600541dd83b9084a44e2942c42520fd45be1ca916e8b27164c1565283884a0ee2940c2c901e549fe252818ca4fb1784315480d8f56203293dc089055949e61ea9034a4ef1b5c8c15275802a028c0ea4245868a09128fdc41923f549ce29d8670a4e3128c2509254a4df17743ef526d88360172935c5dd100d485e1e49216a4d30f5489e516f884e45ba113c5dd044d499e16c8228a453045c9148112a4cb0adc35952638486468a930c6dd06ba1d0a92fc35b022d497640586f4a4b7111423852598afe17aa92bc4a9094e49562b085730ce1494e0f58543037549461e0913ca49f119c8ab80b1016a1a640758282a49b033c245441d883a1f7a0c1c2c9050906060c081830559492e2268488a49304f40458116a48f0fec08b86df05cd491624c84d2a4870234920c47f08a100ce0e58014806300c401982aca44b101491248038832200a8c5c17b231548fe90783faa12307748488874a47b426408c523b800a074a829d16b20a5412e2ee82350452412c02b48278e6e14da3f0c7e1104d48e68238060a46f1204228521b872a) (ReplayFast.packedGroup 6 0x6940d388d5112a28e44b3895911f64e7415d8371017603763f787b1002e0372461c3f907ce020430493a2916f0fe41f38235045a08c47c8910b1e9d227e1638699039a0a1a43bca2510ee06444684877944a234446182b906ce2354512808503ea000402688b70016069c9d283710fde1ec44348a09113e241c43b80bb0d720364506809705961a3c3628287037a074485685b903ba2812461ca2513b6069446848b794de4e8497381a504aa22dc1a588c2a5cf276c537c91f067a0d0c0c888f30fb6232251cc8bf034a064448f8958944b021497381f693e32334473876f243223aa43bc5a30b6616dc2d6939f11d629844f88a0d14de06441b883d707aa0ebc48c87ef073a0ea451c882310ee28929d2c74b2432278a0fbc1f511aa002c44a88bf057e069c0d2819112ce256448f88fb273a02ec1b887ef0fd621a43d881f701b225d404b82cb0d1e4e2414385c503a14b9e0fa8235045a020497393a3802e353a973d2e7002e3492973c3f907ce002c0e891c325cd4e860c8819b11994e7e3479388a73b1d2c3b5877112f225d434a91f0a7370d541c8539985b63afa9cac05300a206440c350ad857242b40fd539385960a12830c0ad09a215fc830538985961b129a8c05326a23e42901c2cb0d1e0a0a899c41b2405387626480b094a3014452880211c6529460288e1d14a1422619688be9c3f0c844aa4e1d80a2014c70f812305b638748258e549c3b01440298e1f05b6048c1f39089226644444648023003e390470e80ad074d44ce84483f907ce1832844c0512111062e0c58974a1f30fe41f3860a94a3294471d50898aee008c7204a51803e008470e82791c6528a687c88ea94371a6c05690d093873afc0928f28921f0c6c86c48e39d7e047473748d5a112029c05583f707ce014c02788e31b3236a446a890f032a06b426a8df91386444489949c39452294425c8a1a921f238c46a9089009e36a40298d99271237b405380ab05920fdc1f38195035606b426a8df9024e373413e82791b7e08bc6ff938b1c061b0c2898477121e1f6c07e89c2a7170fe41f392f98e22182a46ac04f1b52014c6cc80511aea4e246f69089014e02ac16483f707ce0fbc46a8195035606b445b88cd09aa236c0b38df90a2637ec5148505106e23ac15e92f891c74224053825f07ee0fbc028939327164e541168231272206540d581ad116e233446d8f67229e14143ed88c90442230c12983611176239c07082b90ee607640f7903311c61fbc2d693978f8607ea9cad3932716422405388bea72742240298ebf01ce4e3e00b8d06a71742240918125271608b49c8938f1f1a09e47b253919e0a09e477c538f87ee422405380ab07ce4e360d684d4a71704940919089014e02ac1fb83e7271a13549c58279035a3c129c6cf2901ce005c6a4538ba112029c05582c907ee0f9c26a84db0d2a4444141871306521b0c4aa80fd11f640fc0cc910f1e65457611785df048645729c4c2c92712030c9c5819527114e2e04180f6a71302149c4938f2112013c0288da92716048c0928f051e5209e428d8ef9225a08b447d538b810a013c6d49389271e42240538051116e44b428d85211e523ccc9c688ef0dde4e2a9c6c04f1b524224053938ca71f422405380ab07ee0f9c02784d51b523ca409288db14524e3688888c905b64e2e78282791df208b445f5389810a4e1e0298ebe9ecf08b41188f6704f238ec0b38f8e9ecf38cc0b38f66a7033e3413c822d1ec94dfe1ac907aa5a704740928ea4a25b38940b38f2aa1e3020c07850898592014c02793811b0e36649c39089050a373432c82db023e0bac0d088c8a1134e1c0278053270236646c383f707ce43c408d81211bf242240d684d8a113013c9c08d8700a6366487881211bf24e1c16490f50e26380c1fb83ef032a06b4040912d211203d428082a3259143c69c3938126fe0e149c490f10342013c0298d9907ee0fbc19a8195035a1f6c45b850502ce37ea878c69525a644448785389a70e4dfc027938100a6366416483f707de08f490a8dfb032a06b404090890a014e1e0278da92703007c9c05385810203d29c0d3811cdd4e0e38d860aa703005c0408cf6a6ff013c0288e1d003e35d29bec1211b3128a69be84b5096e28a29bec8d5096623ba9bdc395072e4d1a41bc77520a113be41b84eea6f309d410881cea6ef050402c53758e3219c29b9c4d909aa0fec38c870708c2457a994c7a32651187e164828080bf187c02f5179a2f212fa7c1c3f3002920d66ee82311f052016909846d01611ea640287ab24c5187e3d488350c3d4dc6002858507714dbe29d8598906f20dc3d5805ca6db023c0b68112a6d709e40e75369828a0e2419c5367840606d40e753658112038c05953638aea158c33853618a1a104421b52b787c64ada211c3d708460f4a9afc2c9015603d29aec4130c6610da8b3c05309520b848b3535388364d4a9adc41308694d662b59357881a471a901c7a30ffa480c02f47bb83a2075c0db827b0ce10f762ee82db07ba1eec083518f8922463a9aac3c91dd94d4e3fe87a30756017423c930aa67315ac303531d894a11fc0498450a5cf15dc1eb48638e22181a22ec3bf1dd90a2e05f886281bf12cc33f845c81af037c14580d6a4670adc35a517f806e48ca6c6c40707410b4602282d101dd01b603687150d26))) (q (q (ReplayFast.packedGroup 6 0x37ec0b385291bf21254285819d083e240c48f82bb06da1fbc3d880d9017a13ba293c04f01ba36a228bc04f01ba014c6cc8e03092e37341c48da8892f049c6d485291bf10da602f874b243225e487489748317017c027805301ba36641fb83e709b237e40938dcd06d2380c90c818b27490da602780dd00a636641fb83e709b237e40938dcd1b520e243c687db06690c8621092392355017e06e804f116e37fc2ee887906d2361c0298d9900a235d402f8e0324320c8487a832d274a28a40908da91bf2149c28f8ded1bf6105424b432180be486406e804f1c0621e453b83851b51017e06e804f06d2361c0298d9907ee0f9c28b805f023604846d492111bf1017e28b8879009e037445b8dff070e1d2c2ee82ef00a636640288d7511aa1fc4190883d115a27b44e682bb067a08841b587eb110248546fd888914fe1cdc700842100bd20f643c804f01ba22dc6ff85170fe20c841c3874b05de014c6cc80511aea318463288d50be627d445989d505760cf4110836b132a1fbc3f58881242a37ec4448a8b0e6e0d8451e824f03b20a423f8c8e70be623ba28bc879009e037445b8dff070e1d2c17780531b320da46c380511aea2354888832d0e2637e409088e711922334445833d04420aec1b587eb0fe2220441e92151bf6222447987370eee380446d86330a2d22de43c938b243203740278e0310f20da46c380531b320fe41f3860b21ea0cb438d8a29024237e243cc369009e014c06e8d9907f20f9c6e6822b04660b6c6df8dff238637f430586090d2a444444f9389116e27321b4c04f01ba21e46ff836907f20f9c30588f71b9a4e2c196832913e2380a47bc3f907ce013c06e88791bfe182c88886950c12014c6cc822b05b636fc4e691c3039a37f49c488b7925a16dc4e84879846608bc6df82791b990da6027805301ba366446a83f907ce002408d80b11b520da46e68127045608cc16d83171bf236fc6ff84672386020404283d713764444508436981ba013c6d480dd009e09e46df80810036334a06ec00901ba046c46a805306d2238c05889c308ce008c788436981ba046c1fb83e700a624041b4852909b21c4c43c929b024604a472f487987ee046c1f384d500a6119c43c812300463b4a43cc0231ef90da6480887901ba046c46a825f0016002490c8369023a048c48a88f7123202c42308931192222dc11682351e9e3e440e8870326c524c638d8279123708b411a8f6a92333a1c11a871b1d5124561fb83e709b206740d8891b1206246448f89078cea4b4247bc0dd023624041b4811d0246245448385dd0d2a4864256887914a22354498832911f625d44b88959033a1dbc47b841f092d24c60048f930e3e3a1c36880b1099221da48ac0dd06d2048c08e890110f2046c46a80090e363e4c74380b109924e940cd88fa920f486446a80091f2240447548707016225d499990ce920303744808123024a2454969490181ba014c772812b025e397c767827900423b2247bd11112ce22544ac89550a2a0aec19e904306d921e606e811b14a223540b18879024604940b3890111ee241c7ff8f8d0a464c22483c3f707ce0fbc29481b309b20e243bc91551f1d23de4808a5110f2059c06e8125024604740b1811b11aa014447b890712624e04969493187de0fdc8a7825f07f20f9c004851f226a06cc282850109aa1a54162832921ea1b44222920b25f619c2483cf671d4d23de90c890114a221e40b380dd024604740b1811b11aa241c9698e871d5623dc753490794a2037443c80231202059c092812302c6046c48389159f1a09e40108f64920f002446a80b12432119c7be8fbb1f6623de28f88f69203037443c812300a6238c010939091ef06cc0c5c329031521e69c3836980a602049c740dd81ba22fc43c836904623c12448c8bb0b6e23aa43cc87906d222448448f330e2223da448c0dd06d20fe41f38901117d037643c836900a6013c06e9111065a057444889551e0a014c9cc489184623e4c38782351f21037606e836906e20bbc193832111220da41fc83e71203182c47b489190f2235444a895912aa0aec19e836d0fde005c00f87b101ad0dc61fb83e700a6013c0ab815d015a134a06ec36907f20f9c1b8860b11220bbc193832101ba23de11a8f2e91131b3c39740dd90f20da446a805300a222544bc895912aa0aec19e86cd01ba23ec0c390eb09be25f43978889217e0daa06ec95911aa225415d8879017603741b6489187f20f9c1b483710c1621e4029804f00a2057444882c5121e245447b88fb12023afa47bc051120e240447b491580a601440c383550a3a0e42480d12d0a3a3cca47bc915123624042f993509123014c1b4804f02ba0fe41f383710c160144448851d272a23dc483912d1206245448d830d0be63e42483c05304623b3a47bc05300a223ec461d12d1d7d224643c80531f263bac80882db20950dc6029804f06e121e61b48053009e1d2c90c8879274a29dc5148371865a0dc243cc74b24320b1443c83270652439c47548798e960e441ab887910ee22448538a8314f61d545454891a20e239a43bd0db14990dc6267815c86d323541b488c306e20b1c0048699039a0a0c0a288d1016201242e4839d010a0f5a1b4c87711aa248c45d8891034a064449888f7123e0aec05d823101ba0da2461c89f06e3230c11a88bf0322) (ReplayFast.packedGroup 6 0x9ac53285170d1241444f382d3127e2544172875d0ee629a452187db0da24b8c38f84cf065d0b960278f79046a371a135c3e707f2182452e896b00c60fbc2f9826b05ca24fc12b82530b82279c4c58a590c521da430b901c85cb09ac2d1896b14ba17cc0319219134e1a0418983e707f2182400581d5056625441378f790fae1da43e289e703f609540ed898a84d725ac52e85f307ce0fe4304800b00c648640ea90730d8e24fc4f389510ed23de20cac7d32211036642e864280c7018c4e380d921b2279c4b583191316014c8408a65061a0b9448f87db14d21d2c0ca89a705620dac52e87eb110243ba0cac063138e014c06c82eb0cb241ec14a90d912d6002c0ca81d1050503664b58063138e1f6c534874b00a20bbc1c389e7068603648888a65032a24fc15c836b0fd6220496f861104d60d6452e824f0c2a07bc52c426b81b20e1c4b58259032b018c4e3911114ca1f6c53487f107f2013c1f7825314ba18ac3c5898b0be61a3c9c486191c26083c1168f7681b3018c4e387db14d20e1c4f3834305de1d2c02989a705620dac3f787eb0faa220406c825314ba262c877861914ca4bbc36b83250e26191c17688df04e20a8c14a80992176025c9c288a681b3279c3ed8a6906861d2c4d382b106d61fbc3ea8053127e2544137868114ca1b5c176835904b1018e03189e7092e09544c5406380be002c0ea896b05e60d9c16c87f100a6013c1b881951226018c0d088df065e03f46c9822d1d89018e3f882d906ce25ac179805f06e20654489833d134e0ac43a5836d0fde1ec4434800b03aa229c05d891b01b2269c3a5842104d6018c9198a608c1f1a343074421801607540278dbe832b269c4b5804f001206540c888a711be0cbc057809916e636021b8c05f0fe225ac210837090f319d42db86b2907b076c0fd480d8d0209c23f8c3f907ce18223f3c7f30de91cc633d826e8a570b14293c6950505145e3c182cf20a113be267853686e3013c00581d51b42002c4b581d506e1125e110896a884308b402783c5845e36c21b8c2351dfd0da633d9232864308340e8431980a64dfa148c3610e8d08fe365872e83ef1da41b941e386b218aa0c5c00b02cb486483981d281bb005c70040638e96017c1fc8053009e002c1f780511aea366406e87810eea1a240c58e010c56189411e816505de1c443898dff1bf2177424a81e300c6094c1b4406380c60abc15c82b10d8a170449441e3809e017c0058253063225f2031c34306d61fac440873102ce107c4068062831f2204396418b81ba1dd43c086e5009e014c6cc80511aea1d2c02f84210486177c0b282ef0e221c4c6ff8df9092a062c4f689ad14fe1f7c1588343109a0dac2fd85f70fde1f54812418b809e01446ba805f07ce002c1f7862f0c6637f46f68441078a172c6ea81cf22ba36fa0b2c04f00a6366402f8dcd03160b6c4db899b060a255206ec0dd009e01446ba805f07f20f9c00583ef0c1609646ff82d320fa059436281d50b8236fc314822f226238020b2c0dd009e014c6cc80511aea3184632874b00be0fe41f383ef0d161aec3468dfd074e37542a589e714ca262c4d38241047e090c158830906d638043f7862b0e6e1ce414880b902ca063c48940dd809e014c6cc80511aea0dc43bd81f7009e017c0298d99047a03746e683f907ce0fbc028860b066237fc1ac82ed0cb2199c0f1824f0c4a0c842e090668643013c6ff805f0016073c6df822f124625442dc857c83c708f402780511aea017c00581e30492073c7008dbf045e0c821b8c78d009e017c0298d99047a03746e687db0661037616d80dc86d3256418cc1cf044b08bc6df41f782ce36a42918dfa81bb0bbc02980dd20f60d644c189810612265206ec0dd136d062e02780531b3201446ba83f707de1f6c83d82e50a0a0d646fd816711f903764cd830913a9017e02780dd00a636640fb82db00be062c7019219044a25543ed911113f1089602780dd00a636640fb82db00be243c4aa418b809e03740298d9903ee0b6c177818b0236017c0288d7504ce0fe41f7836906321f9c112823d0486380431587db136e0e3c3bc877f06e108963e4822486d31d2c02780dd00a636640fb82db05de017c0288d7518c2319446a8053112a255415d907b05ca0d6447d8369129907de0c5811b00be03740278dcd21120c9c70f897912b20cf46d48907028a25d4165868f0d8a0a1c107892303ee25720c5c18b00be22fa1b4c1652099062e02f804f00a603746cc818b22220da41948dcd05b625521b4c3690316013c02980dd1b32125c16d911100be255224bd11100be013c02980dd1b3223546e6889512ce25644aa82bb273a03f419e8e0306da23ec38987ef0fd637e43d88881024212d406c8961017202f44b29097088a25f424384df11110da60c580dd009e0da427784971b5113be0c5804f00a603746cc88d50012047c0938d871c3a37e224bd11100be013c02980dd1b3223546e6889512b2255415d80fd067a23ec81f84971c060db438887810a561fbc6ff897112ea37b4434863d0d71125e3a59219221d0da60c5804f00a603746cc88d500120ca487a8dcd0162049c2648df88317062c027805301ba36640288d7511aa0da470184970a2e149c29485231bf237ec090816709de067444744ef809e014406e8d7500a636641b48e030a46)) (q (ReplayFast.packedGroup 6 0x4b8e16a80f2a177161c85d52e186ae18aa957c249255d4b4e09d9160a5a31aa435285d4a58308f494352b584be098c0e752b1899611ba957c24b05594ab68d18617136d4a9682886c30d1a136a884c25f22114a860c08247806a08042cb8246a073161c81c529d870e486294dc78124314a1e1c38258a49304bc0918edea48b12ac1fd523985824d32218c511086148ce2c891b5262a18944a684870cd21d12910c1631061485634c8182a4230204697520b805e0eea8ffd17f09060ef28f3c63d263547562ed86310bed3e560948f949d173a2c75751c58d4e189a25dc491097546ee2a8854b1ed146a600780b480c3105498d929500c14676094812f1d654656964862aa31f09dc8bf518d8aa23da28b4c6a50d4e1e3a74ecff308aa3a7210bc4270b22085c98a91510411457e2ed86330bf1457653f8118a2b3211484c878ca2ab0a5c12746bd8ade1a540eb4217884e164410b85d5262a00e435e82ad22a3092c39c8626a277175c2ea853b0b053d0e13c8f42a2730ffc2928440a2630ffc28d9244a017402c2a78f6a9e0f04dc783508981124222896c351063e2112894c399036e0052888c5b5161d443e3488582907321fc39645158e5e20e428a510b8c4613fa884c2c5055920be31185ce8bff20bc2ff50eba0de0bb205bc277016d43a62448508a1cf1aac3538502a1bf0b6c56043dd892a0f7286dc2df0559433e34b846ca19711e4285850089bb137440845fb8bba08cc2fd50bb847a189a856c6df05d5429e2cb83bca12f3ca43788f04a113022c0c4506b92d602d405882c920d5419e92086709a2f143468b50618e761b8a826c0bb0f5d412e31183bca087003c0ea40eb81d64672810c495261922262488888a03b1cdc28e878ea027023c00a4fd7a1a61aca7ccc25f04c6074a7c6c21104060ab27c3c13b022d164e071808901a50f0e24a812707b908761e1821d0b260ee27a7c2111e9d23ce00781ce82f7014409e891f011602d40bb817b11e53a9e2148ea68bf71bb42fd4f7984f20cc27bbc40b26ed0816102918c9ecf023c08c4f4f84ee073a7a1c08b027602ba783c49f02293b0613c80f2947b178451e4e59893e49223dac7b51cb204ac7604e598f6a3962769c25f04c60752767c20b04ee075a75cc0551b223ae2534c16114d20572764c495024a12fa762c279028a3ade1c283389d570f8c1fa860a9d4f1aa435580350779387e70f812f0256399a70fcf07025239c270ec44508d9342e24a84911a15385631b86392025384e28685131ac5371e28685131e85370e79b812b1ce9324635483bc98cb10248ff496587be259220ec4910bbe1072630c20b14dd2dce12f8261066d2d461328261022d2a5e06480c3015d2a2e77d81251d6d2a0e045813b04f202d253fc4a923cd29ee1f1929c94ef004c0e74a6f84ea075a534c08b0231299634c828294c30cc452ec13505d9296632c86670b01294635580cf0559293619881090671292638892c894871aa49504a3d8b22465251cc4090e36053489a4a318d221602512c8bf101d287e13c81d6900b032c40247af856a1eba50dc663250d284615e92b493f3488489e436d8cfa0db24facf9916a1192e161864a93e3104c9604731856e1cc24f6c32d20c1062e82e818a90f31d8443c49e7847645624eac40d255906a616281a893a3101c95749cd806e47124e3c25b204118b61aa862c86e316941b849b788360eb24d6c4272641269e346931293370adc9704995818e4bc24c5c17122d121d62d488749307102c9584981864e286a295c3290a5525f63c0912892f3101c1d349758592370a4b8c5e7227525ae355913892cf1a2c86f496587da182a4b0c67104f607524acc409270525561ca83fa9067102410d856b03ae471c0e881b5036e181c3878955000a20ca4aac3c30b4248642e74833809a44a42eb44f1906613c2402c0c7090220124a8c6990af525365248624927f14ec2de902a92631264496c51f09a924a613c87f101c202ba491c5710749247e09e915092330f047764915893a4952489c40f0759243e24f814309b5241e09a82df02de0442481c171094a04d4089490185aa1b0a47ec42507f523ee050801491ef1044286843291e71fc47eb48efa432175a46fc39722bd235634686be919b104c3198434917f124420b87de916f18a431383630bd213dc3a248b3894a4a92456c4bd0822416454b48a7880a475244ac3c10741043e08791ba911f045408c808b02c1107e20f805c911718f4816462d832e4d22313c62d07da189a398c73121964992444c50d261a20a48c7486b811604423f8c395007246a23edc581080a15f21cfc39f0af6102423a47d5818e03ca3d8c67d0d9a17bc37a471380a6013c24bcd911f0d108634d80ab03050dc60ef861710d50db618685f50de90d6633b85b506330b0435942e585864cd2135c2c10b6e1ae2031c3f907ce013c00583ef00c625ac1358a61063224fc12b825313ce2974304898b0ede08841ac89c705ca1f6c0ea8a690c56444430c8a650be640721acc22d045e385218cc31900be254218cc319001607d40e8896b00c60fe41f3860905c90c661fc83e70c1229741358a610582018c3b787610b6e1db43aa89e714ca290c53492ff207e0d5c36892c91462244c99984df017e208450f426b92d6018c1fc83e7001648640ea8a5d0c12) (ReplayFast.packedGroup 6 0x22525c6d2551dd92dfe946931a96e3481c82491de96d7213c9ae4ae1a2d650223f9d35307ea44ca188c7f315c20c5c1888bb495c31fcc5bf831516d51fce185830f060e2dc23d8c76905ee0dac3f987b08df31be432386fa86e71a8415c81dd188d0dbe1b9828906dd2b66158912b25b12b4656882f906260c445704ad195b22b4418b8bac95b30c0417f8ad896530c4c1808ba8964f19ec8809264964b2c945c68b2709da2e5a592cb8f164a13945944b8f89ce13a45c74c4985e60c341828bac97db40245f4cbeb17d231245f64f539f223d4c1178db6a84f0a5c15380f6a54f4aac953540b880a502a496c403125950961e0802f009946368c68f8097d71ca45f54a118eb22842487c403121d4b5e206937685770aec96b4a31872628c2a11c63d259d50362b1940ca4bf022c92f4adb8d0e2b6aa10c40d281d490e2509242a2bf008c8af45938056164a9b9c68d1c3921e61608878a497032c925524782a64dca494c145125148be0299246a3d310249174f99872647a23ddcf990f754c869908c028caf022c92f8656a83f1ccc3125125893e119c48f907903324492a0ec737085647ae3158625047a161c8f5421d805e08721b2c73f06f60d9210ac3c1005e08542b8804d235f24641d283df235d4f7e2ad93dea81b06dc2ca940c842f0efc10b541b8c4a25348c354198cda196c23851bba43202ba7f5d119267903160628feaa18f1a448638582a01746ec80554179baa08d47db4c4b98922fa45f7cc4918952fae5f78be918922faa5f7c7550eba1d3c5f74c4b8ed2312a624c76f0eb231225f5c7550e9a2faa624c765189128463a6875717c919461a18a108a9719442a5854f1b893e1e2548f86a82b24641e0802f14364c32973cffd244d493e04589f8921f022c09e8467249e4b9c48743ed8bca0fb40178895281611141db541380e64f02a08c4a500a623f61ca88fca55b1e943ff8811255924b6233892ca55b4ab498d51658a464592939c4a109460fd4215873725961824312870924e545d68ba9408a81f1c44965530d923246cc44a479f827e01622fec1eb0a8616721edc0570f3e1e74428905907b617f2973c15301164c3472c4b69859e1a2c3c386c295cb06bc16687d495b70ad404e82728cdf2594315465788de022c07580530cae19bc837919315b602ac07182ad1f1a06d40e980150d2e237a56dc46f011641bc9098f4308da111c57246578cae4b9a337c66f0cbe11b2569cb1d16321d5c58349f596d227d456d8ad105e62b4a56dc30505f22b6a804d009281e2f8c3ae8c38a81f1d6c3b98bf0a0131dbc3b6875517cd364e13c81d49b03373c6c081211b253fe680490030a1a3fe2804c50f0a223fca7ffd0091fea144c7ff540d8bc6151aa05d255123150261c98403258d370e6e18daea80f102438792caa80b2ffc59a84e9182d025622680cb0129500e34686c28f9b0d5c1a886e289bb13749b040ff882a04043d285dd046a015c02e80fd01fe1f3411454018f36105411a80570236499a9ffc14924394ff6107856b03ad318e2f08409258d31469fd8c51002e318c63d53fb810231ea9fcc40527f1318e03d8c62a7f315a422e53f7901e1e8c99553f5808200529f9c4050ad218129f8c42f010d098e131825f0aee07529f7c03d010d4fb610692b4a7d7102490d53e9849a10b42f08628a363098c132839523614f9e15882f12256211a9f2c0b1059202d29f1c20f0ad64ce419681d6a7c3102490687150c0d4f7e2b38c64a7bb006c6df4f8781160b847c351c9a392136a9edc6990ce14f662b8906487bb0f7479b5021a0423afa1eecf0907ba3b0a9ebc0171b5141a6834936f27294f56521920ea7a7022c0ae53d1880a0e4c0a9871b227a119c8ab91e9279f0fac26d53cd841e15c450f53cba27a455c2b883d4a5ff083c97f53c180de4f029e4d2c31bf94f069e08da8a78f18cc31b8d64a783005c9e053c587aa475a48ac49b12294f0e3878606a78301c468a53bf80e234929dec08b1f0d475637591d4a7770b040fd53b98116499a8fbc585037647dc1de53b78a7a17ac32c857ca76b08bc11a8db8a767254c0e1896ca763031c24553af846208b47a653ada2be360c0128db8a2bf008400f8e7a909f213c8af4a3187320f841f9860b146218229d5c50d1b594ea608e8ed0a74f0ce45268158886319042184a558cba29529d2c41d101d43168628123025e39829d1c4b51d494dd60e18f689d771c1c9ba4e6b9d76047473550a58cc24292561cac320f62da2561cabf022e2b0c422830915993d4e11a8f52a7431804269539d828a09e4197539988c202340584b4f969a304c60785af169d4e562c281d0a7233c2c8f6527fa4fe045a7a9c2311ea54e3e22a90009e17082c10082ac98473c2c0978f389843308c3b08c2083db103c21941e983d207b415652f184624bc29c4c259270f0a5c9c3495584623e2a211c42312aa0f4a9c3c295049d4e160d88258a707022c09881169aab384c6aa85111ab548b60079189034202d2913c409245a136c3819226a7030204712537f8c0e1c5c906492d8932051c496535182f20ab29a6c3f509b5395e2098e56a6432ffc3b48bd8a62716842e74a8b845a2a2a986c32301694c261168efea5ff15ac50f52fb8dfa19c2978c22d1a393d4e1168f529eeb08b47ba52e78cca11b271bc8f71c6d)))) (q (q (q (ReplayFast.packedGroup 6 0x1a64210862d0c3e0e9405380a10d1e1a5407787270356095c2eb86071ed23b0c58a886b214201bc5ea90931d1a308c5c2918d0de21532849c54b1bb52f565c18bd51ea53b0e5578af103822b12316c03f04fe10f616481ab01e500fe0d582c901ee03bc16482850e4e10f472c9093050601e421080a100e2428401f8acf0c5931fe90583b7084e161201fc2c918220834050825f25a2175c2af8ffd007e020c01983e907c2237c9bd84d509b61e1436885090a69304636185170f0e135a567cdaf1d86048c78449c98d4a1a9c3c4462d84aa2b745678221158910f6164828521260a0c0778727087a18b49a4886b1392487c03c9219182231fc33790698ad6175a63fc7230e4e424c9a482c9050a01e4608921906ae18b44358c7f18824046041853698ff1c8c03c8c7f1f2532be65788551f2132be37786ed1f812c8e58d8b1f0eaa2c8a620cad3162e1d9c3a78b0c962f2c7c3b68b0a95db2bb457b84b315dd2c567848ec3024e3cda337cec31b5e3c2416d866e93930b246208282887b0b24141843d041a03da21ec0ef087a4b44657481f80e203da21ec43d05920a0c12f87f9036a0a148498727243e00fc12a88fb0e2723044658221118919be1188ac0887b0b241be82850142424c39380f700e201e433740ef8b464e7c1648257035610f414280ef0d32011c5a5466f8222125a21ec43d0356095c4e482550cde09fc38982c9103d1c4e05385a308422d2c3898b4f0a7615ec1c983a116060f7c1f28d890c56166a21ec9c904fe19bc12b85a305922c5421e8b4b227a42e221ec25f059210844e482570cde0284053827f13062c5435485a3008e303c26b843d09aa0fdc1f886d516061fe438f443d887a100c8084b1583562c52337c1ab04ae0b243378b15903e2d3a337c9c904ae0b248348b15081249fc2b180a704fe028412a81ab0b46108412f86a91ffa136c3879349054219bc58b859aa4ff168c42581d1238e1612834c28521ea1a643034b158356095c16480a7162a2d2c389927f169d1c4e3899068a4ff27242b1827f014209542d1842104be19bc58b87f10b3541a647590f311752c5e2cb85e1084e3624315466f8d52158c12a81ab20d242cc2f082a126923fb481893b1265a114433886fd0e6619ba58ac1ab103d2ade58b8b15156e16ac55c4b158b6e2c5258bcabb163216b458b50ff8c163aac95e50a186aa35f2808c04704aa06ac85083d1010e1fc475391270ff218b2775c0e707ad31fe80890031c063bac0938c7ea1b3010c6074f9788a21b8c3384d898d4e0d5c8844d7d82220612608c35506f621ac24b4c0f835e03da1fec3d307aa0ff41d3485f90be30442d88c0e9883083490f4b65808e40c242dc54916ca216a61fc2331b91302e6058c3f1afa049c6c44c3f823e43fa605c1292189302655785b515e9272602f82c90506196c30f920314ca168c4e48257187d301e6058c070b56302261fc84b0b3a0e545a583b124a623ea4e4c2c90c3e029c050852b2406299439389c903c22c0c4254bd5862e0bfc5ea4111a4fe0442581c1eb1605272612b83f307c2181402c885b16ca27244b68a6706023d4a5b2c5b50b62251242dc94714f216cc531472785920d44393942d0505212e4258b651882216c61f4b7f897212dc50e4b0383e223ea393c3510592097ca178b0305ce1984393919320e91c9e12a90d905920d4417390a516fe50bc581907b021a196414287f103b2097c3308f0b0dbe199c84c8845021e1c9c21088fb03e60fa41f084db0c564e8416483e904be3c2c210862b0b3250d407b803d286250cc7cb8675286e435449c543789723ca27cbca27151225dc53c89930972186418b8f96a86b3c2c2dc81d0a86728ac4a48a850cf24352a18c8bd11ae23c4476867f21a950bea16909298ff08ec3788acc98f3316463f812f18f12dfe0cb81a3160750bc1a88b0322c241ea581c3eb07e22dfa554c35105cd2a965528aa9160213b45864aa989d2139c5814aa5954e2a942728aa8a3071b5c8c1542f85920d44142942d8cb20b9a9d0c5a30b312b1e5648acd09662b1a393c1b50e4d07960198a6483c307940f0530ba05a48be946933c909f213c466440b88164a649d0897896ff0f8c91747df8f461f7c02e848f2615200e401863716fd37460118dd0a3d7106c8f5542b8d7e41743448604a27f17842058141093e44fc914860aa85349b499e84e708654d4e33b86b483c3078400a531b899211ba3a0c6770b621aca36cc6d90e811006200860aa5f7469498c86710d36075282bc051085a415a8c3d0af06c6061c0c691870192045a92ec2cf25494936267832b0e45491633d92651f7f4974433455b8ab6483c38485670c0d156e304860b0ace156c97d454d8aa215347df4ed5872a0e4c1e94c3d85b63b525b1c53f037513d627a924c96c319b433384aa96bf196433385828a8b004c0dd866d0cce15149224b5d8cda196c236485d818613dc0c4485b8b5a2d82425c84b10b62d7c2d38b6290b716d42d78c3c909716dc2d585b116b917062e0910c891725ac00a83b301a2122a322c85d1109162e30b864510b6212c434858b0c921aca778cf9305b63bc296cc14f243948be83d82e7011612a4917523f872649c491f520788c64406235920ca09349c495b4c47a4da4a540f64bad82e605d47c64ba98bc210ac8fc4b8f880a) (ReplayFast.packedGroup 6 0x97c1ba802d008e1754968910904fa464c0f5801500960f9c1d0860b0cc900b601f831b064e0b24020909f01420de4021804512ea01c40cb804706ea427c34c80a7005a095421e853b0a7e07ca053c699064e0c6c1948d8922121aac35490e706ee2a945a78cb680870b241e281af059203cc26b81af1ffe010434c803f064e0ca416482790cda303c021843b078e14dc29a80a71856429c24c92e90b060e6429f88fa878f0f2c1e380f888773aac21d860b09b614dc1e583c70a7a160221dc409087614da1bbc6a90cc64b445a783770a8615f2336c03f064e0b240d784d70652010434c83791ffe09e4336901101ed19b6053913d12b2199689d80f88c5b2a2c10e454b87260f8430585828a873aac9de8ee7014e256226bc387007d10f62c087db074109f69bd827c86ef4b64283858285a30d5c3a2427d87260e641f090ff0b05081e26b8da483771ed43168daa822336546eb81211b050106088935f007e04444ba80ab0d360104164825f040603cc1bb80e50cca11c20dcc54315d9044608882c900f240ba088c27d16ca10f401f80a105a201047fc832706360ca416483c50372081c1c39219037604445a58e0c82230f140d58375169604447088ee70dd62c4a0dcc2c9087a00fc13c83c504fa2d941d282d11ff20c9c194854b1b7237743db81bb0371152e7fc803f087a09e4168866d0a9506ee60488ee837306e40e081ba8cdb0b241e28b6506f2175a13ec0411ff2400413e81ab05a2010403c8daa84fb19b401f843d04f22d940208ff9064e2e0c13e822f170519b65b2843d074a00fc13c80411ff23ec480085511ec918b68648d7e8a87150c25c84b51805150e5fb84b717e90b4616481ab05a203ca26bcf13025639a2168c2c905a20f160d58e5885a32d9401f80a105a206ac1bc805500820c9c18d82c904be0dd41e28b4b02223b9c5624111903e0442168c37916ca3fe401f82c905a210f413c8257046a0c9c578825f06ea0f147ba42d183560b4411a84d685a306ac7fc803f0256150c1688c6d1cee0dd4884823910d639922a1c1ab1ff200fc13c8519846a4c2228ac83b0a31135e0208ff91e710de694e803e84fb349c7b882351b82141c00e8f5a840f307428a41b9958e081c0dc8b94840f12e425b8b888377081c0dd84b709662ac2103cb5716b612d455e41bb9af22aca0dcc4b51715012e1fc8f82808300fc193831b06520b2412f84d7035e3ffc05390a1214e081c02083f10936127424c902320ee06e4050827d182206ec1bc83c5009643642e78a43002a150c84943c58bae40f42e641bb8592135c0d78fff214206e401f832704fa30440208499040e011429a83cb0bad06e626b81af2501010626b81af007e0c6c1648041277a03ca020c03f0652135c0d78fff064e136c1f090a7214230ac05382c90372147407980a104f20ffc1e28041009607849fa8d89231a06ec929866d25050f1601f8329064e135c0d78fff185606e416490a10a3a0ffc8a780f32432136c1f08207214e0dd48848b0307890ffe1aa807103090f1602385d2844b246c1128dfe843b0f146d041b9807e0ca426b81af1ffe0c9c26d83ff040e429c8508c2b014e0b2407985350efe0de43c381b90d52290c02585cc837300fc13e80a106360ca4164825f037208749d88f96840f135c0d782c90c5a00fc194832709ae06bc7ff90a7040e1aac9bd8ae504f243149cf932f267e0dd48848b0310962dda103c03f21420ca419384d7035e3ffc615831b040e1a9c041921f07c601c490581970a11487e01f832909ae06bc7ff83272142020c26d8499241706bc1c38534840f00fc26b81af243e0d5c850877f2432097c1038d89265e3ffc99f804710d62d2c5bbcf6916ee482a90fc03f09ae06bc164921f04fa03ca90fc03f06520c9c26b81af1ffe429c85080a706360b2412f909306ea06e2905c0291bb546361fd850907fe14d20dcc39904be44248c981b9002943160f083752211429e1f383f709b5428626b81af243d424e7fe8f968407080c43544d7835600fc19383291ffe135a0ddc279037623ea7ffc2c9015603ca7fcc03f0652181a773cf371dce04946d74b05960a04940908d8e960b381c08e8eb295fb361c9be8df88a2b2c4c57e84b316090d1e36584e9069e145216ec34705b9018e470806300293c5e46888d300293b0e57d867916113a3630c92ee874f10141d346458bde19143214e59808a03da6e8c6790cfe2c7a6cec1db277530263c385d697372b7c5cd8b0a95e330245784c0796122c142da8ab290bf217c6034c2b87be4f3a613c0fd1d7d307660e84b5096e309a60ecc1d097230aa6c0c1b70ce134266848cd5024634c26bccb5509722d6a611c3df07c61412605cd9d1f1d2f5e7c98f8f0a223e2a5eacff91ffd065e0cb90a097370c045644b238072109c8534b1d96461d843a68b1c96371d8c58d4b178ec22c5a5c2cdaf16ef008c78b4acf80e235e40118e4490d706d40e8403f96ca00fa393cc0b0e4e431409593a88e4f302c6c0462d814203ca01fc05f007d187e0ed92388843076c9dd82c10cf24d0a077cdd11f01029e1f2934c807f03bc3938421059200fc34a868f0d3218b430f80a710d639644c18acf04ae175c7618f68959f135c0d78acf0bae086c07b4b15962a0c5c1818b76962b2e6c17f8bd6851713b4145486b807e)) (q (ReplayFast.packedGroup 6 0x25ea845c95b060227da842d08512b60be44cf508585e60bc44a95077a0ee254c4d98301133941de83b89570626275a83bc2f905fa25ea69fcf331a7e01ec7014d3f80460e4c03d80811bbe005c69f4db987e60f846dc504f858207fa823c39507260f32819c9f713660bc44eb50278d2215ea053c405014d408e07189cc81ab02ec06a5013817a0b0c87b86b48243365c6c281211bdd3f5e14f829301e93ace029849f27d53ab62378450906304d40b888309d4709949184e9d89a602b426c4e778ad637f270fc807102137ce39e927c84cb0994049936282db05b47b34431882210c26bfcea30a1e3a8266cceb30a223ab208ec11d22263a4a60dcf972166189260ccdf300463ea2606ccd9004634f2602c6a90d4a2d3a5fcc783110d2e7e74e8fa2973b12849b14b9989464d8a5cbc64117fd2e4e5cc8b9d172e1d545c94b9d8eb61db45cf4b9997322e743ab8b9097bb0a842ce894c8b3f2ea42028eec8a8316742cf85410e7e10ac31545ff805e07c42ce44c19b1a40d422985490bfe130237dc3bf2369193688f939a8c3b106430e44598da21a243ba871e8503219c405881b10da210c3a585ef0b621e4437d86f3058a0bbc32684590aaa025c1404bcf89a24702140c1bd05012ef604e902283c31d9c0f0436d838217d433e85b506b221b4433884310161554326836c84db0af43a090e3207907e615981f9257209b259bce1f166e35fc0968daa970f1b5c3924b5385ea0c1c5d540eb9e9e003c0754b379c3e368a0ffcfd703fd00ae029802b20252be616190f70d6d2a7e895836e8d6f19e435b4a158d2e39da3d9c0bd0f651e5e05d83410fb919b634081bf04de4ae441e4663856a026434083150f2d0ba63c38900843f09bc336902683c312cc37c40d78ed20daa052cc1905d22ef40528871217e2f746028771057a035c5c3866320662cda06bcc0517ba30641748bbd15f202965ee8c050ee20af450b8a15266a2fe45e78a9f0d6a1ae433a86770b46306c606904716a6227c16381cd012e029429381e105de087c01e80d721560dba5e7cbdd180a1dc45e78b53208f09ac60b4bcf97ba0af43b8933517f202ac44f935318190ba660c8c0517ba1dc41b48c1917ba30141748af98ee221c485f836e85d31dc415e82ef060e0c241788af918362f3c1748b3725ee0da2331c30d18360bcc1858bcf15f20426084835b0cc540f619f836aa06316dc817c1bf0e6139860ee81fc9cbf4c9c02b4d9ba2fe0ef257ece61003e366a034cafd003e397a018c03100d1408e15a880ca03f027c04d88989fff22f446381c311c1238e4718dd49ff3026c7524f978c4a07bc3154f83880a15dc3044b4997fe2d242d68bfc982b2f6c60a82f717992e362028b8c9eeb17f42ce8399002919262f086248a9b3f042a68f5a8ab31bf430245578aae19242ac4f71804e3a0a55fc2fd157d383670690569b031c4413c936896af455c5ab91a4893b127497984da98671c1438b88a70aee118c6c08d92943730c4619876517c111961ae82ec87ef100c44a845f08ca246401783c107d60fdc24e8c392362286c3384c3b8712459261cc6ab0d520ed248ac91514f52f9e61c8c3b0eca2f9a772cffd08be45ac974411d823a04ac7724e5f9d4a049472f4f6580f2361a760c299052a063273bc39d2109396604f82708c03180430183fa9c1b126c1fb83eb27bd2ea69388ba89b83053c02c4db99896182a6bcc23d203d349e9149080964f0adc5934cb787e60e641cb83e90ade16eca0f867098bb1bf438488de98971c1438b88de983b1a541424c118272487209fc13f0a0d175640d880b0baa115a1aac3550319201e4158807257e12fa456c50d092222b2607c235044f090c13e822697ef2fdc7824c09811650025fbd2a724212fce22584f909552ebe936929511152e2e15c836a95271df43a1451995ae0274549421d8a3208724b0d1a512c12e2675f8b83a622477a5abc08d16ad2dde23f83bc96af054c13c846101692c7e081882896372c6c590875f16112c6e3ac8771161900e601c859707712c5e06080f296270f249ec4b038bba08cc8c244c589961314268917295e317844ac4aed8a262eba572c405074e490c0534ac787ae4d2a55ec7050ce12ac60479390955f17842978fed0a6d2a2e12d8341209e207a1a3c4b30ea20d1a4bac3510f0a0c7c1c8491b86c21b44964908b0e42318c38f48ef8eea4b22443c2cf0d8120ee1678787280520961c8939b06a2045240fc681061209ba327c1d12405191e346890088b3191c32784588fb70cb486147c989da0d3c145823f104a221a3dbc68f27251ed60848067030d0a1e34782cb050d1bde06893228db30304016466d90861f5a332c0bd01b5198e19292768bab193c37b457d8db243ec3054543816202cc13c815c8a7f0e3c8b2453d899611b226bc4c908d910f610781d6887716ac50243cb97d6312c5f943c7846a31721e2d201208e47321d0c5f9109a1f248d5437984864b3a1bbc5dd208909f6823932a832f0efc8da83e50bd20e8477684452331029e2b9923e8143144c787402da06206ac016404b873a11ba01fcaf5155e16dc579402d807e0b24760802c808b0e5c1c983e109b211d2021c04316122c5c583404380862c7c3b38b1880871db458d40418dc6237a016c2c90082427c0508975008a0de434c803f0652) (ReplayFast.packedGroup 6 0x49de0e28f5ca4bb0e4c96d50118bde25b25eec19f1a7e14dc1c980a125b6294a412c3f108d234fc1c9839102ba0d5c03f80a10a6e294c3a78a5688d304e409d813d07224e6c1a88a68859b004492e9011059a2f7432380b4859b0fcc1f083e92022497416683f1104a459c008811316a204740cf8d3f07320e4c0099185215602d483a8083043614dc0e784690b06290c46f5011a4ba34fc1cc83970022404405a864724ee11a498887610e9e4af454453119a7e0e641cb8a850eaa2a3495ec357212a0cdc9a452779f5234fc92e8011202202d432391730726125c837837505da0cda808cfa91a7e0fc41f083932156238c32388f109b61d9c46e901101e149767d4819f1a7e0fc41f08393002202bc8558bdd11c623c4463888d0ece237441d84db11ae027474986eb1d2d2f7616786a51f52067c1f983f107c20e4c009800707d200445a8882522ce237c345925d040e23c44608bdd00c542ae7d4819f1a7e0fc41f0839907260e5c008917311c6081c78c811709b639142f885f314ce2a1434b8755212a2a327d4c3e100b139164bd8ddd92ee1d844b9476391e223b43b188dc987f13dc8574bdd802607541c985f51bba08b47ae411d84ae04740cf8d3f07320e4c1ca8255187e3ea403a808500fe20d4492894f17ba16648558e4497bb0fcc1cc83e9072a2f7431492bd07213ea693b863b0c7e3ea293bcfc90c823eaa61fc393072a25cc41a807f00f20f445054835906a08d461f411d833e34fc93b811d06560c741939310a6470e4c7db53118726095c12a90b914ee4c247ae9283124a24bc1108926a61318ec4b992f794be17d453e509394ee0e4c6ee8f5d250608b4492411d870a49dc0cf83f107c20e4c0088059023a0dfc12b90b910b6218444390cd0d1a02d426d820690b7216c84950b987320e4c00980f90af609ec0e7411da4ee067c1c9825711d222f42d685b30b6e239447088ed0d1642e2088c11d02214afe0578472a57b0a5c2ce466394fa26bc45788e9122e02ec33152b98d2611d2955c9af13621d544da52a7807a0f3a94ec0fd1d994a0e9d981bf038226a2940c9dd0b8a436287bd0f721b1135e34984d6a4ff0b4c828527787263ed2938c399072a27ac8868932a47f13cc242523d94e216c452d4bdd87e60e641f4839517b948c60d891849a4f08844e745af9a4e16bc53c45a98b4a16a44a2521f8d4e484636888de903f0ac440f50c58442274a717c4b311b9347e1c9839500920f422c4c393072a324c2c48ca68e572a1418689f285ff0e4c1ca8f7b0b123e120cfcc5107e60f8430483f307c234fc0cf90c50c1628c43958d1f072e4d8c71782fe8e570e541cc85990726324c650872b194d0bfe0cf8a3105fe482e0098861187b259c0e742ff87e60f8469f819f218a182c36b83950732166468f83f107260044884920b21c6487c9088a8913b21db42d58a571f023f2c17f82f9187a185c47a89b5023226641af81a8a4231d5490889d304a208844c9521f94e21d5453a521187261d5430a89470b5a3f2a905cd3f22120fcc1f0860b0dae29e454089cf0eb227bc1108255132116be2d789449c8b3f2c1218e44a40326444c98761132d46d650785b7126d43161ca819f1a3e31441f483f3262e46347af8e2f18353d7e1f083f30c1138be1f983e1073200341f48f7f0da2438268fc19f1a7e0fcc1c983e91a3e32847178f55a62e329a717c393072a324c354872b8b1218d4536419f9a7e0fcc1f091c3033e1cac68fcc511b711cae1f983e10c160e4c35286a7190e442439589f1a1c62a0453c875913dd1cae1f08393065601641168c5e833f34fc1f983f107260fa486289f105360a9435286a7192a4c5c6538639150229e439587570eb2327452589ef229e067c1c849f18726431462883f307c2470c69f89f11eae3e2c3048e2f0c1527c64f88d1f1a7d3b2636890e29d8f25140e189ae9a3f31441f983e123860e5c304860b220a1b5c68f8ec712e6273c17982f913de14ac4d74ec787e60f8430583970c12441436883e90c723b1c31586490b7209548714ec787e60f84305860923860e4c7af8e2f845646d42e2895e9a3f0e4c9558dc893e30e4c8628c5107e60f848e18d3f072e0fa44f88f8b0c12182c88292010da225cc8da86390b7218947c249f18726431462883f307c2470c69f80211eae182c1f983e123860e4c1cc800d07d21b947bf8f5b025e48044f88e2f00e2005c68f49f18a260fcc1f091c307260e547aa83f107d2004402b87990f3a1e6c3d190591022468c9368ec913e208f40b18ec71ebe48f4315520187264eba8dac3f307c20e5c30491090da24412050c0a11e2546361f983e10c151f361f983f1059e1f341c850d9a1b229f453c876513dd46168b28a4f14a61d84525517391e223a43b088eca2cb459453e876d150945963b3876314f144ee5008a130ece282a895c6d121c62a043ac8a78a22726943af89b4a21325fc4b9875512ed438e871875d0ede2a2287fd0ff0eba1da454650ff95021d4c53e50f78b8a282a871c9fb0eaa27ca86cd0d913ee1d844f950d98ede1da454250c98ede293a862c08507263c42855c5ad12dd234e46e843f11a542861f883e926f6142276ac0831da9349e2d585ad128d0c561f88011119e0c5469389f6a13f267c17e89b8a127297c4a085b714c5422e84582f305ee))) (q (q (ReplayFast.packedGroup 6 0xe5491f45f59a7e1da40cf8f770eca3b5c4b98a5f0bea4c8a3b2cd3f0eca067c1c989771f6e1bac1178f5a9eef0e4c69f819f195e1da437280f700263ddc0e890f721713dde009904112ce3ddc0ea50419a7e1b948204b2591c603dc0cf8d3f00262c948558723065a42dc0ea869122561c7285bc19f1a7e0e4c8989417216d44c60cf87231a7e052485b839321e208bc78c50f187263bd285bc9770ede25ca855cb252143410469f509387320e4c0df81c11366299c82dc6990b05410607b90d89f8b212431888749f5b1a342364ed787320e4c7d64663833e0e641c986630d1615ec2e28a128cc70e4c0098011243226cc0e982d3280628ac76b88b50166198a76bc20f20c52c960098b251dae07540e88f77841e218276bc01312ce48640e74b25964a25ec471819f07320e4c7bb8ed71f5b1a2c2c14f778726480c143814f282d3b5e5928a6712f6238c0cf839313660c140e28ed71e992c96471819f1a7e1c8c344832d17ba2c943ae8a5f0eba0cb44d7875d065a004c3448bdd03aa25cc76bc393282e07140a48ef4964b238c0cf8723065a004c3448bdd03aa1c74368839312fe26d45928a6b18eb17c493b4bdd87320e4c2bd85830b8e29da592c689033e1c743688a8091c703dc0cf8d3f119e238c59288ed17ba1dac3af88f111ea1a24368871c97bb2c944768bdd2432231a5eec8dd164a23b447180f7033e00441338bdd111a02bc63a88f10e461a24693c71d0dae0cba63ac267164a23b447180f7119e067c69f839907260e5c3728753195e23d41998fb7212a1bac3468e93013a235a5eecb2511da03dc4678d3f12fa23c43b488e8964b03dc4678b251a7d238e07b88cf1a7e238c4768b258ede23a2471c0f7119e34fc47188dd0ee623a2471c0f7119e04744be888d0992235c00880b1072648644638663813a3a4208ecd3f07e20f841c98397002223c426d876511da191c90c868d257d03de07b81b1023918b653c8a810e9a29f208ec0f7034a18b447180f7033e34fc1f883930022066c0d591ad015e484c12f90b7023a292c47489cf122e03f476b8c751d9a237c3768a7d0da2486454083ff8eae29e208ec3f311c603dc3168011035602bc909825f023a067c69f839300260fa459286630d4e237c12b86d1010a09548c283ff0c9e16e43144663a432238c0cf86631a7d2c9603d80f68c5b238c0cf83f107c20e4c1cb862d0e46135441ac69308e5198e1c98835172518b669f918511c61edc07b819b0356198c00883f101ee066c0898d3f00f618b2471c38501ed18b61f883e10726136408888f10ece237228dcc6f1d750c7e0d884d8835f34fc00880af016a06bc323918481ef04740cf80f7063e095c4b98393128a146c16689af037e3bd228dc97307260c9c7d49416863f03dc08e819f12e609544c88257128a0c7c162839106a2349a18fc97307260b344d781bf1eba08cc7a640f781ee18b4592831f033e1c8c5ee8d3f22123eac1ab851b25910c7e592862d01ee067c69f83f10726004403f831f06560ca408b941722123eac46086d111c64ccc05a4b258a2e03da316c0f7033e34fc1f9839307d231ec1ff93170c5a1a2446f86d105d118b607b8d3f033e0e4c1ff899504320fa41f9931718f604741f88399072e0044592831f06563aec1668fa9022e028429b8fab0c5a2372592cd3f033e0e4c1ff8995269203dc391821907e60fa4592924d1f5620d403780791eee095432692a90c564b24820823300d93eae4b4876d12ed2c961f8839300223ea491480af106a238c46042198652416a07bc19f1a7e0f841c980f7058a08641ff899507220c9c02c8b251c8a42ac13c821c964b486407b421981ee486407b811d033e34fc1cc8393230a095c21f8e450bae2f7434c83270b0609e485540f7833e34fc07b8b2504312f761c9807f10692c961c98e4500fe505a10cc0f7023a34fc1c982190c7e39141178f57059b083c53b42199a7e067c07b811d1c8a0864166499587e60fa4412c35325c108661c9801304320dfc0e78f9104563d72166c19f072634fc1ff80f71c8a0fa41f982cd04aa4804315822106ae0e4418e853193a61d844eb40f7833e0e4c07b8f191a7e067c1c983ff0c7e0fcc1c9801307d20e5412a82570c52073c85a8f57250608bc49240f781ee0b3c36194030cb21a2c89882d1033e34fc1c9801300fe095c0e79093276a25ec3a7897e85d3095431540f781ee0b3408e82e9104a0b3c1f983e90022500c05985310b7e262612a86288a630fcc1f883e107d20044220807f0a6209540b081590c560c7427b8118904b067c69f83931f6e0e4c3188fb888d30b3c1ab93030e850ba61678d3f0726028429b82e887ff0ffc31f86311f590ffe7d586391f9d0ba669f8a530e9e295c1ab8391063a25a44e2822104aa262207bc0f705d243c45ee42e981ee0b3408e819f1a7e0e4c009890125c61a2c07882a30106086c9a481cf02aa424c31f93b51eae4a0c49240f78c8e0b3c16683f107c203dc269815307224e6c9a283570106428429a40f787e20b34167846905d2030c1ff80f685d30b34167882506ea053c167811d033e34fc1f983f107c20e4c00983e917ba020c4ca82e90882140412a82570b8a16fc0e790930d8618a431893b50cb21d0c5928fc485d304740cf8d3f07260ba4345843d24ba26cc4bd8a67276a) (ReplayFast.packedGroup 6 0x50c08d819f1a7e0e641c983970b6a32bc19990950d1a277c25c854c8a3705540a1811b033e0fc41f086890da2487c38e829325490c3e0aa81430236067c1f883e10726146c32384db061e050c08d82070022055428d8647016a0f841f884db072626cc515809f1d2612d452986850e99146e28d8143023605541038011015e16d40cf8393061f0c3c7db45b587e20f841c9839709b61a34239430f82860c3c103811b01ee0e4c19c88548a37050c08d8207002202bc07b83e1072622d44d98099060e3a147348333215e240c89a874c85eb0bd453e877314a50bd63b4876b1495081e90c81558c62055428d90a105ea081c12f8695243d055607b8d3f21b203dc4f9851b0cc6314490f86910d2a27a40aa85b50b4e49c217ac51b0286046c1c9801105ea02d43498c97243d146e07b8d3f21c627bc69f80f721c6146c69f80f721c629e2331cd3f01ee198c86c468587e2004408b8c3f0225198e2d1863105ea055228dc75915010bd60cf8143023603dc69f83e107260bd402c94170eb2256a17ac25f0d2a487c1f0839300b2505c4bf41558286046c07b8d3f00220bd405a86930a3613240aa839313ca1d5c64b8c99242227ea28dc1430236004405a83158d260e4c1cb846c85eb050c07b819f07260e5c103899f056e19ec17a872305de266c43387d31cb24ae44ef42f59a7e03dc0a18c5102360e4c17a89fb0eae279426489df013e146c74282fb062a26e217ac6d10d4e046c1f883e107320e4c1cb80111d76237c34989df09aa027c81f8e8502260bec41689b8840f34fc1c983970eb21dbc41a81430236067c1f0839305ea1c8c331868511fe016410348ff8286046c1f880110e9a045c48190ae8cc7050c08d83e10726198c0cf83931d2e1c8c0a1811b07e20f84008811705be01641038d83120608d4964897e8e9b0e4c08d83e10cc50bd60a1811b07e20f841c984d50e9a23fc742830705ea39a44da899d0a3e42ba47fc11b07e20e4c0088685207e044c416881d11c6267404f89be91c70bd494e481d91fe027c485474d87e20f8408d84d507320e4c1cb80110e32146c34286a7207e425475d811318e6245c07e89ce8d0b28b404f89b48a370e641c9839718e2146a318c143033e046c1f083930c61198e02c81108c630164592454d813e3a4a0aac7710ede292a0a1c1550286153447180f71a7e18c486c876f0ee2133c525463182aa050c2a688e31a7e18c4267874d149d18c60aa90a08beb436469f43c787320e4c4a84155878e050c2a688e3033e34fc0aa84cf08b2115e31887730eba295a0aac45702aa050c07b819f1a7e0e641c980132432074c331868b0ed2207222bd2191a7e050c0fa85f521fe259c0aa81bd0a9a12b447186630ed21dac22b43c7828634fc1e38c3d0d0a43fa61ec1431a7e0f1c0aa86630ed203dc0cf83990726004c0e8868b103b43dc2bd468592ce050c69f88e3078e055490c86630ed61da40de854d095a115e4d78a4b14be1a1440f84cb0eca1f645118a37103a110c22b4165802630f40ea41558a9a238c0aa81652406054c143416582aa050c2a688e301ee067c69f90d91a7e133c196869521ae0592592d41712ed055607b8d3f02aa43640aa81430a9a238c69f84cf0ebf1d348648a4a8e9b1dcc3b88a7882cb059452b8759149d05963b8875f151105560b281550beb238c2a684cf028634fc93f85f48c632a043af8a4a8beb25143b9893c878f1a942a68399072e09ee75d829320a105560b288e30a9a133c0aa85490286067c69f839304f64a0c642427b8d121a941cc8393072e3aec46f84590dae444c0e18f4d05e227143af89d882cb05540b289b3142609ec838894884f7050c158819f1a7e0e4c0e18f5d04f63da42df8a7d14e618c4848427b9a7e18ec53e416582aa050c2a688e31a7e059433e876b0ed212b487f89af14961d940e184cb146e207c51184430fb2207422b4165828634fc3b48f7682ab050c2a688e301ee067c69f816521b23b5c0aa416587320e4c2678165221e29143b88a6282cb3b5c522877314bd0556533876914bd050e07b819f1a7e0e641c9814302aa160c07c86912501055607b89e90286153447180f7033e34fc1c989ef02aa27dc86c85ef1eba42e407b90b720e505561cc8393072e133c4f2875b0eda27ec4f986a708b23aec0aa8ca3078e256a0a1c8e30026050c13d8165065a075213dc27b02cb03dc0a18d3f21b2059490c8b2482cb004c0b2427b8a9a238c07b819f1a7e133c4f289ef0eb61db44fd845913e5050e2a688e301ee067c69f814304f6133c348871f13ca1b44166c9fb0eb627ba13dc0f7033e34fc4fb83931f6e1bb47be414391c615340a180f7033e34fc1cc8393059a17d413d92810af517d64fb8d3f00260cc40e7896713e61d3481d89fa859b0e641c99337065a0b322a6c8e301ee067c69f80130bea15344fb8723065a3d6c0e781d50d22259c38e8ec913dd3d6e07b854d13ee067c391895b065a267c1c990c7282e27a40a481c521e1153607b819f1a7e0e4c8558f5b01f227a42a686eb1f6d3d6e1c98d3f033e42ac7ad80f720823b5c4f490b7217324cc0e0895aa16f172c4ee50ab9a7e1b9407b90d90dca486407b8013164a482c0ea4b259a7e004c94089dd0b96074a2fac5f516493dde7bb89449eb73d743758f5a9eef41c45054765872e)) (q (ReplayFast.packedGroup 6 0xf3222bc393101a2ef404b809914464ac48b94333856634fc0b2876103260b141bf89af17ee0c4c722431787320e542d185af0b3a29c2159cd3f02ca0c5c9008a79040e087c0c983f307c20aca18bc25503250a1e0b2828714f234fc103821f03260fcc1f0825524020ace6ee860b0be60acc86283570dba0bb418e8684856742647c8830113a50a1e69f87611415087e5448761150105960c982cf0d4a050c1038399072a05943e68391053a0a841ab8351132a237c90c89b513b21684339868b05fa285c838821e82cb06bc0c982cf040e0fcc1f482ef02ca055483885bf0b8a486436186730cb2087c1ab898915250716941894112560714492421f9502252c53a8a6b136a17bc15981c3043d05961038a1705de06bc0c986a501ee34fc1ab8c511b72095c18b8fa9029e06a412a81651dae0a1c9848f710a9e280a18bc19304ae1a946288db905de0fcc1f4839504aa1b1c2d184690b6a03dc90c801303a20c5a143c95f130e24dc14389a0862f0c5c505895f004624dc2f781c11b890c5e4c6894112da26a4143c2b30cd906be69f913b03260b3c69f8207066631441ab86a507e60fc41cb83e9072a06bc36393470d8616fc32c82d10e86140431480c3255d06be0c982cf2806050c69f820706660d5c1c88013002206bc18b8861064e172c2e280b103a20a1a18bc9a50ece26ba0d7c2670286064c1678d3f040e0ccc3528357072231446dc83f107c2004426980b3062e28744528a4b013a115c37581af02ca3b5c74181c51489115e75885ef0c7629142e28eae862f099c00880b30ece288c18b88ae8327047469f854d0bea04740c9899f0d0227bc4ee815520e217142d185bf126627a44f582b3038607742f78456832748642fa4143823a064c69f81430a9b27943b389ee862f12cc04e8ea48287069c0c9811d062e050c4ef83f107c2233c26d84b9035a233c4ef8011113a02c47fc41938362064a28dc393072e1a3423a41af92d21d9c4b9419380f606bc0c9433395021d9c52b41af862e48640b2419387e60f843058385062e0b3c10383f10022480c28d9099035e068c0c9811928060fc41f080110a9906be1c2820707e60f8430583172406146c84c83f109b206bc199454d8166134c0af451b92fe26d41898f5286670fc4008811706063d4c39388c0862f34fc91885f486070c5c460830312ad0c5e18b830111950c3e0d881a511b909be162835106360e42103c2071a7e1ca4137862c80830fcc1f882a506a2010217ac393072e21ca137c7550e9e2a12103cd3f0026081c17a8143061e486419989b30d0e1b1c5b485a304de284a199cd3f05ea050c187867f0e9e081c00986c716d2168c505826fa0e216fc0e9826e861f28ac3a78a2284df1ca41f483f30c4a34fc1378a6714fa26cc4a48a73038618547b6426f8d3e1d3c36589af14be2514536825b0566070c29c830f26f628dc22186550fa2210413786ed0aa90c3e4d78453002202cc457809d1d010bd617a874f0ea2292a17aca7d0eb6294a103c11d1a7e27dc3a789ee823b0d9c69f90d9023a34fc10382f5142617140aa4207823a34fc53382f514fa050c51586831426055483885a30b7e252490c8a73057207744d98539038607ec4048fc50f7d050e1c983970022191c3469403061e0b2c95f411d9a7e0bd41998143040e047428d8d3f0ed20e641ca90ff1446297c3b28c430cfe282c51b8a6d20e21a8c22185a90a72251490c89af04b6070c40f87d10fae195442186e70aa9146e69f876906ce0e641cb839512ce1a2c85a890121fe288c4a288af14da1d9484a867f05721a840ee8a37139e02f412e833d05ee1f743e89117135e43dc4304333840e34fc199851b21fe34fc3b493310a9a282a2dad0b50c5115361f481550b7e22da28dc2f51a7d0cce69f833305e904761c983970d1a0c3c08e846c88af14e44044333840e34fc3b48399072e43fc4c889170eca0cfc51b86a3017e0ccc52f89670d16251448090950572076c45789cf04ba0bdc3cb909c866734fc3b48a0b20e2251490c82b903b626bc0e18a8a861f0e4c1cb84cb1f59050e69f83670286436408d8011061e191c90c80b4861f046c00891ba83330d8c0cc885c828734fc1b3814321b109ee0d6853682ab0e4c1ca843f0799050e0aa811b0b6a050c69f876904f612e4511427b823616d4752415582aa4864103cd3f06ce43620aac11b1a7e0d9c0aa85b521b1055669f8769028605520cfd01f1346026445141559446027c4d74143872611ba07bcd3f061e09ec87f81430236055413d83330b6a081c07b819f1a7e0e4c4fb899f1f6e1bac7498099013e227432389de84f70c3c07b8d3f04f61d34166c457059909ee28d81550d4a0e641cb827b0c62146c264815512fa1a2419982070286046c07b819f07e20e4c008871f0dae045c3b58e6920a2046c00883f1022e1534037911e8ed71dac00f8dc9023e36523b5ce851cba048c6c1474d861e03dc69f866388ae2792318c51b02aa1a2419982070d4a050c08d80f707e20f841cc8393072e25f4264819d254a0a4c46f8ebb0dae3a442a6c11b00220fc40898393151e2074471899d0132226a28dc1550d12081c0a1811b01ee067c69387228667081c0aa814302360044199430f840e05540a1811b00220c3c199c0b50c8e02ba187c0f70a360c3c4cf89f702aa) (q (ReplayFast.packedGroup 6 0x26f20fdc0d707e20fa43cb84ff13fe07ec5038a17140213941f983e91416189430a900683f7285c500879713fe13941f883e909fe284c1f983e103f6282c35b85b9140618142f7900483f7284c3c480fc81af282c06b81fb141e0d6450b87551a7e0b4c15e82c3056e277445089a10f0a0bd40168a1313fa031c06189ff0f922422169c2d3141e282c50b87551a7e0db41cc839706ce1e2c4c28871217e19b4177875d137a098436b899513421a5433882a510891d76179895e8cdb0d0c3aa836a86b3282c06b81fb141e0db41ac874b0eee1dfc50989dd0cea0af43598871217e094c4af8987061a40f21b6c399072a168c2d5910d140d0d6669f876f05a7095c4ee41fb83f6285c3bd80fd106e284a0fdc0d705a607ec509878120a107ee1f483f301ae059439486251416281c30a83e10dca171c50186050bde403a06bca0b126e0d64507836d142603f43a587870ef6277450b82b90686035c35b8a070c2a16b40ee92df11061f0c01481fa81af0d64507836d142603f43c389dd0ef6285c1a186cb126e282c15c874b0cda035c3f5888121de1cb44c386150c8a281a336c36d14260d6450780fd0f0e2774186895e86db0d645078a0b0f0234fc41b8a170eba27740d882cf04aa25d44c389bd0442257a1acc9371416004c35685b70cda175c501836d14260d6469f876f0eaa277450b81b106ae086443ac9a103a64dd21acca0b0e961ddc1ac8a170d6e219443a8a0686db280c50585b707e60f8437280fd0ec217bc30289a30efe27741b6895e9347282c50b86b71082281c30a901a8cdb19b45058d3f01fa1d545098a170d22266e628921e8cdb282c49b866d13ba1e143bf8a13142e21e4432888121de09544c3466d8e9624dc1608a0b0b6e0e641cb8c510cda284c3488777142e0d0c4c28871217e0dac4cd8c5d0ce21bfc1778691170e257c17989bc9337282c1f983e90d524c5c9688cc10c2a281a4cac30512bd2616359867909ae27f2336c3670e961ab450586e510f21f5c3c58871217e19b44de86dd101a2684184903112bd14f61c983970d2e14f24bec8ed060e26c22d3c5a307320e5432f86910b4e217241bc689243e0a4c41b47b587320e543da46cf84be1a5433843498d9e0d241cc83951d1a1cb44be8984931f0c144ab436f8da21a248e7418f9f160dbc7c887eb0c66063a4c4c5f113511d7e4ec82f312fd0cf61a1833d13b111d605684748cc71d7c4f289f30eda27ba166c2cd0cc525f6308861516ce27aa4a8c399072e451448086709217004446b80b10e4d24061f880110dae1bfc08b849687ff0ffc3ad8755149d0ffe1ff8a4a89af0e4c1cb84d691ff1a4c23a48e385f23e3a23ac393072e134423a48b7935e06fc4b9485d87320e5c42e885b0d521adc34890a2914b1d543b68a568d6f0e641ca88410b31186e30d86b71501186e30c861b14d9228e00981d325063da2246c4df09d2139448e848d147d21d6424861510e9226e1c983970d3611b2439c46d14310da633d836890bb16bc4a18a6d0b6e29c233fc67f20650c5e18b85af128521564a485ef128921061f9800d000e0fa40088395106b3e5c7ba86248b4f44342d340638026001c00880630bde23a240ec3990726416a406c399072e097c9ed476b913a267c4f989e10ed6277a3eec95b0612254a33fc67f213d1f5e35286a70f151f3653c8a37115e26bc3b58a228e9b1d3453c85a78e9a29b42d38a5e8e9b48f42d285ab14c5171e2e3874c8f6b079c2e1859c8f2f0fc41cb83e9072a121424480cf0a091dae04e901286d30adc9a08368891b0e5c1ca80cf09191d4630d92ee823b047407e89f6840f03f41038a8c8e9b0fcc1f0839907261a2c3a6474f813a2a7a3a6c60b0af51d0e376897b202225ca376d2f70dd717cc2f88a668dcf19643a1435581860d52361c4e714811a8616086a08d6f185c53a46a38c2a263a33fc30905ee2672146c2b90cfe1fbc336828d13a61a860fe90d310f119b615c866c851b0ae414681dd01ae1a7e17b89ca8d070b0443c81dd21d919fe43487c310f207f40ee8a708cdb0cf417b80d68c8b168c07e874b07320e545b385b90c22280c322872c8cab0cf417b836a8c8f297c2d68a5a862f0c5c2d785b714d918ee0de9092843f0a7c10f404186ae0102166c50b059918c63458bdc8c5b022481145598bca15622fac1910f6917062db8d9c856b0ad488b45b5805e31fa2afc30d165115563ae8bee8a9f157c8f9454d85861ada22ec57108b9115e3c2924c87db1a245fc4039884e00e207ec6e501f90e7e1778ac28667106ca0e42b3884e48ca143c3e507d909161f19272843f0a648ff41998d2e0e7a0c9c0fd023a27dc12a8d3f01fa294c8b28a7d07e6004c1f483950c5242d45338165129216cc4bd81d103823da42df8a1282cb0e641ca85c081fb34fc0b280fd2309050e02383ce81fb05940c98143040e34fc10f83570eca0acc34e8761146e0a1c4d7826f0352273c8b986851f52097407e88af058602f46138917266213dc308918700b6093412b9201128a076c12240fd87e20f8417a819909b6245c4e180fd1b310a1e1438393072a0ccc21f83ce866734fc1598761066622bc023828686670acc15b82871a7e081c0b2821f0ec2064c0a1835706660e4417784570fa6219c4cd85a308d30fcc1f883e1072600341ca84230106) (ReplayFast.packedGroup 6 0x290c46f81c5191105560b181a70a5e142c1ca815b02fa198c71d8f8b188e3e2206ac0d702860e4c0088395044a07fc05781550dae4c6c46b88c7119e2234343830705620ad404e87d90f26243401e80d50cca22e427a88d882ab07fc23283e1002202bc0aa8d3f0e021bfc02c872682ab035c00880af03fe1b5c364866b0cc2089403682710e960e4c98d819f07e60f841cc800d07d20e5411689f10c7e18e40aa85bf079e189475a80811efe14da138c663065e3e2a116c19f00262a044e789af13de24845118687056209c456c87d10e9627c43f1907102aa171416e88a503a6245c0ce8e6483ff3144112806d08ae116422b822500da035c1f98399072e0fa41ca874b045a4c5c7cb88410c4a237c8a285a30b864c3c3398693121a011c0ff422d906e035c1c98395045a0a9c15482a111be1c2c1e7806d01ae004403889751afa1fb4297422d872a035c1c983cf07320e542d08457106e089406b8049062e2444197801101ae011c057869111be1fac024874b08ae20dc11283e100b2198c53b8c5b0df208b46414911931e035a41bc465106e244469f498f87260e541e683cf0092173a4bac393072a02041e7491184c20e641cb82ed05d60a948a2483784c2115c112806d13e111961f88b5100220e641cb8465106e4514914483787e20044089819d07c2016438fc02318b111961f88b510022045c36b8457044a01b422cc9f11a7d115e352868911bd08961f88011044a44b408b422583621e14628806d044a115c38d853688af06c43c2885907c234fc1f983f1073200341f492ab2212115c29b8535229e3dfa22bd18307e60f8402c8399001a0fa4326939b00e20a6c9548f7f1b220be4465422583620f8402c825714ee25f422c406d87c2004c35386d109de244403682250362115c628805903c2075412b8459838a008c6d0422580da40fc3bb89110d4e1b442778011044a0bbc3318723105a133c841422580da1ddc36886a709de089422c868508c91166036877703f5089603687771a7e2444368887d0b461a9c277871f1f223e2c34884590c7e297c53c89af0aa2271a036c2250d4e1b4427780d700da012412b90992552198e84289b9131e2672112c0d710fa01b42e586a707320e5c12b8c510cc6451469f406d906e01b44ba8d3f0d4e1b44277891114ee0f84331899f0656016411249758d4e24f61cc839718a24512036c6a70da213bc4888a7712fa21f41cc839508b2173c621899b127a25d40368722927b244422c887d0d4e1b442778a7712fa07144ca8d3f133e08cc49e8f8a933f3eac4b94995872a0e64488845910fa1a9c36884ef14ee25f42e78985988625d24bec3990726443a49ec6a70da213bc53b85a307320e5464081e10b9e310c49e8f9312eb1de412c493d8c7e24f2232c465065d07fe01e8011016a2fdc4ba8b3f03fe067c0118f6483ff3ffc0ff88bc860f0c1c17888ca92eb25f44f9493d94f226bc45289c692432d4c4f7491187e60f8462881e10c1124361ca8393079d050e1c98395028522967638a5e90fb411c06b487587e20fa439a84fe903f24f449d84e711f115662b585588fbb1a0440f887d0de9099e3ee89f704ce267a3eec7dd13660c144bd47dd861a1f7242cc01107e21a943448399072e19c436b8117001a0fcc1f483e11efe312c12a8fa9092e1c4a424c3f307c20fa40dd9167166d211e07c83c714ed1cc64fb89f31266267c4ad81bf04ce1cc2020c29d008120266288c5c8e5b2a244f9897713a60cf4179872d223a2e2a3f7c2c127761f1c43886b88fdb0fc41cb83e9072a43a23f5c39325a90dc61b88a848df3258c4bb89531182027c59346cf838a3da21ffc3ff1512229454046c38cc61e3c69f44e989d2295c361892089d313a448884e5121913a627484ed145d190e128862a8b8f251c593892a8b4f2a3451f84ed123914e61f483f305d1146e12b879089df0e641cb86ce896f42c496e444187260e5c867437194f217cc4bb426784ce0c4c3ee43598efe03f41cc83970dba42548578c3f25fa1a5c26f891d147e3934515404587e2011219fc675057a3efc3594195832a40920fdc1a709dd011634b804483c31a4490f40d781ae28040fd89dd14161dcc69f81e10f1a1e3c3448a17068645a41f483e108820e641cb8c5118ba451433886c90dae26f43ae818e83c307ec06b8a0113ba282c3b98d3f22d20fcc1f0839900260e5c003801106b2284c3c88c51067e17b430285c70d1624dc84a8671057226f436482f70caa1fb440586f503c21be434089fd095a12dc4d0851b015a3c5a19fc1fb01ae28044ee8a0b0ee634fc1ac879114260e641c98397067e171c345857b1dae24dc84a85a30b7206f415c89bd140e19540ee93970fdd0cfe1ac81fb01ae28044ee8a0b0ee634fc3c88a130732004c1cb8395140617bc33e8371126e0ae42d98539140e310c4c3833f0f6226f484a868f0d7621d229cca03141624dc2d9853903ba20240e0c1c112bd0dc61ac8a13141617bc0fd80d7140227743b98d3f0f22059450385a504a6261c1b8861710922164321435998a207ec4ee80d71402282c3b98d3f0eea283c8b48399072e487c8a286950b4e26841ac926510e242fc423466d87320e54308861516ce281a0fdc1fb04aa261c4af912d044226f20fdca1303f609544c380fd070e257c1108359a132)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c14080fd01ae1a9c1f490770606046c15485bb101a008c314873507260e541e7807904490aa603587431e5d0a0616e8a84813710fc0a1407d845a01ac008877d01fa09544cb897b00fa026c90c80b5063a08844eb409b80d608b435380770b461df407e8c5100fa026c59580d681370e144bd918d04ae252431d8255132e28ac1f883e1116a0ad415f883d0f821f4c56d89b30d1e0c9c46f84db1f522124478407d80fa06ba03bc22d00ee026c0d782b100d6095c1378743031e3d12137c393108d06be1ab82cf0efa0e4207cc39314ee03e4367409b87260e5404d82b501ae06a602383d2813701dc116835700d60fc41f0801101361dfc07e8a2b14fa06bc4d9826f0352045c26d8059037623c20d7c77f01fa1b1c0358393072a035c5428765087e050c51f83d11a3e22d405e803d129202742db8af8813708b41c3809a8327064c51588f1096a294a0c9cb7f1c5e235a04dc35700d634fc8c2888703261b9a03bc06b07e20f8400881b10356069426980b100ee0e2407e8a2b116a23c4529809b274501de0d283f10022066c08981ab016201ac1f081b109a60ac4116836700fa035c03b872712161d8c187916311e222344768dd1096634fc05d82e5055223a414083c711c101f60d283f10022066c089882d035602c40d8877d0f6e06bc166407787260e5403e807707a10b361f8801102260f842698a2b11e2275c529891d21ca26ca116c393072a08b406b843f059a0f32183d38f1d510b36158822d00d6081c3c380d7087e050c12b8255059a168c103874b0e860dc42dd82dd060e26442f9894e860f0c5c2f9897f12c6225c36583071d190c5e5408a23115e29b43658751060f21fc17242dd929228ac4cb897b0c761082166c0d707260e5421f8795004637fa158c06b231909c621f890c845b035c116814304e10aa6476888d11ae4c94463427180d6081c116878900d6243402482a900d60fcc1f0801300f2182c13842a98d4a0fcc1f8825f0d1e237c371831b05521eda145c647128108b6145806b040e1e241f883e109a60b3c1f9839300260034116939f0d8a108c35b918d0d1601240e9900b14be250452d85ad114508b6035822d05620ad41678207002617142e586bb21fa004c0e981c51df10ad6008914885631a9410383f307e20e4c0088395008e03c45b283d3053e1aec46f86e306360c7405a428b80d60fc41f082070f120fcc1c9839707d20e541458047268e41d41e984ff09d2171403f80230c1a1d0c704428b80d60fc41f084d3045a081c3c4828b055201fc0b042a980260044059868f231a480c0fd825703a10a2e03582070f120fcc009801101621edc12b807f080209c631881d5038a008c3a18dc4845b081c1f8801100fa06ac1c481a5033602c40898727121622e446988f5068e23c20c7c399072a1d34886885a80d701ac03f80231b52021403540fb87320e4c813406d887e035a035c06d00d603ec0c782cd1a7d063e07d806b22d2202406b806d00d603ec361890d0092063c009868903f60742112cdff1bf637b470088891bf107ee1cc83930b8a15ea0c7c06b00da03ec36181ff01ae2434024818f12fa480c0e2866303f507fe13086d708ad07ee01180791b6d063e07d806b22d224f207dc0d707260e543ca80fa82ab26bc4c4895281f703ec0d28109804636a207dc06b00da0fc400880fb02aa04243618c511f5209541c39229225a1c4c48084970e16008c62c88de8213314422b86d70d920e5c3528155073245143c186890e96042407d806d07c201644a888f511d2230446788cb067a0bcc0c7415580d601b469f83ff0a2e0b32084c0fb00d601b408481551a7e314442c82cc82ab1a94404410981f601ac03683f307e20fa436183ff1a7e1c3c3888c5118ba1aac8a693171f52095463c88c511ea237447488d90c32139465e40fb92ea035a035c06b2536035c036806b01f60424008814309ae02c487a83e100b21a541f889f11a7e0554142829b09de1b5c37f811712161c9c47a88c111da232c179865082ab01ac00880fb01ae050c26b80b121ea01b44f88d3f07c2016412f8399072e45144ba871e821301ac00880fb01ae050c26b80b121ea1a5403681091a7e47c44f841098022050c26b80b121ea1a5412f8399072e0e543c089f3021227843558489228a0a641424109913a02f4467874b13be026c32540fb80d61a5406b814300da11d40fd874b0f0a1e0407d89fb13be27cc44e89ef05ca2194440908d069226e408486d7120a13bc14586ab13c103ee0fd87810f0a1d2c0358695099e069c19680d700da0e4c1ca8155170e1c9436483cd079e14bc2d1804900e2137c01e833d034e0fc403c825902ba29a407d817f03fe220c3f2872f13b21d7c89141ff90d21f0c0ff82b903fa076412786110d721cb20ffc947057a1ae20aac25f01ae0fcc1f08393072a3174304829b14ca008c2b581cd07a2217403c8e7680d7035c1c9839500d60f3a06ac25923c2198a035c0d5099e069c06b814300da0fcc1f8839907260fa4008839500920f3418a85370a5e02cc3c081ff02b6058453b815500d604648a787ed04c23174153897d0b9e07142d08f6123d638ca0ffc399072e1c4453b897d148631ec8a2415581aa042426781a70a6e1e1400880d702860c540598393072a0f3402481550e021c443868a7712fa) (ReplayFast.packedGroup 6 0x142480284ed0b4e285c25c843f03b223d20fec453038601ac1f083f300c618140fe8207034e3cba103c1c300d60f841f980630c0a0fc4269900083fb114c0e1806b07c20fcc031860507e2136c80041c380c601ac3a1414380ee168c031806b008204741cc83950f16173c621814314ce298c4a0898d0cea076c0e190d482870e541cc806b008204743c5807700c6173c62185a3028619f40fe88550aa217bc4c8861f14f107f603b80630b9e161c0358041023a1e442858207047e01ac0fe83e107e6018c3028ff6847f103c0f6928d0759081e03583e107e6018c30283951fc1070e1ca80d703fa0e4c9534143872a0e640358041023a1e2c03b80630b9e310c2d18949150a265c33b81db005248e204cc28b0b5229b42d9894280c701dc1c9839703861a5c2398063047e025c103806b14fa010408e874b07260e5406b879103fa29e404d8765079e19d44578a37007a404a031c1c300ee01ac020811d07d2110403181fd0b8a44e2031c39903861a5c1cb823f212a0e4c239809700ee168c0358041023a1d2c1ca80d702860f3c2e485c50b7600f43c8876504d6026414689471276018c449409980d6010408e874b013227ca135c06b129228fc53988b503ba1eca11fc07700d6010408e82070f15070e03b81c303fa081e2e280d683fb01ac020811d01ae10fc3c841d9834e14ba0e1c06b0082047403b80d70b8a1e2c3eb81c3101a1cd41cc83970d3242543c881d9066a069c011806b008204743c8852f265e36a20ecc39900d6010408e807701ae17143c5839703861a6484a81d90fae203439a87910136004401180271d0e02c40d3852f02a237320ecc04100d6422c4dc89d7061a255a0e1c06b01ae010408e80770b8a1e443c5809b0b76172416b8207038608fc84c41c380d6010408e87d700ee035c2e485c50f221e2c04d876505ae081c1cc8397212a159c339835d04c2004405985a30e960e4c00383950a3a13dc1e780d3007a0ab43e681d904ce070c0fe83071456289c35089388387070c06b423f86ba1b740358765008204743eb83f307d21d24314823f0bea0ce211fc26101ae026c003801101a64aba0fec2ef073201ac020811d00ee035c2e2878b072e081c84a867306ba09843c8809b0b920b5c3b287d70b461d2c1c9800700220e5427b83cf01a600f4156876b03b22a641b886b310da21c43e290bf03fa0dac1a088f8840f004403580d70082047403b85c50f22026c059815300d6010406b8331038701dc2e48a77004e00a473c4153808201ac33f40fd837e26aa06dc5b7209d026633a89e12026227203ed3a511ed01de06b8ed510f9018e33a901280830f841f9806b00ee036c34b860500c601f404c80fd00821e243a1825704aa4a1c7c8909920ed036e035807700c601f404c80fd00821e241f883e107320e4c1cb909508da11cc26c815302a2008c83b8dcc8083026407e806300ee01ac1f983f107c20e4c1cb86a50d1a1df4020846d08e613640a9813d18a245b446f409980c601dc03583f307e2004c1f48a5301322a1434682cf14fa035ca0189a70c1e1df4362807d14e625243cb8a8d09fe18942e289b303a6123430a8a6703863dca04cc06b0d5a018c8c28a7d00ee0e4c03e89b30cf60adc04c846f0882025c533874110ce1f4c13981c301b5026603b86ad01ae018c03584ad14a6461469f878900fa26cc04c842f056e19ec28a86b481b7095c4a44099856e19ec53e86ad07320e4c1cb8395079a050c1e785a3116a00f40249265129221b443787c50f264bd448e8099147e404c04b84730d2e173c5338c43038617044cb4099872e0e5427e848480fb0fc41f0898109b2226a031c0771076035c1c98395087e0f342d183cf009200f404d806b07e60f840098281040e018c53c8a89150a251c45882bf00fa026414489b10a7a18140e98a63038617bc7b54099907601f45428397072a226c28e8485147602f406d87ad110243bc12a899280fb0e4c1cb809708e611bc34d84cb13620264476406380d601dc06b843f01360e4c1ca83cd0b460a04103874b079e012401e81b107e60f841cb801104d619d4358886510de22043c9823f051e02bc14484730d2e1814797806300fa02644d785ef13510a3e035807701ae10fc04d8393072a0f3c01e8049079a168c140826b040e1d2c33a86b110ca2204433886f0f2608fc40581b118f6142c22983f307d21a6c44d84ad0a3a0a3c2dd8625107e15241f0839b00b21f3c4098023086637b2147c2070e96290c46f86c90e861bca144c39300260e5c00880af08e61a5c0e980291d0108fe103874b03620e4c4c084cb0a7a11bc297809709be0a3c14482c3056e08fc54d428f851e07141b4428f936a226411f828f01b509ae03580771076035c21f809b07260e541e685a30502081c3a58a7d079e01244a4826b10da1f1445a82c3007a14e415485bb1cc229ca154c9490b460e641ca85cf14ce168433b81d921a90a060d88c7b10760fc400683e90d4e1dfc69f80fd0a6e14d453e8a85116a132c27b82c322e61a1448e8c271e4214c431f926106b247a4797422d91ae067c446809d118d08964bd9093129101f645785ef115101de03e80770b4608b403583f107c2095c12a918d050203f43bf838f09a60e1c112807f004637fc6fc86f117ed08965fb83f3213201ac1f883e109a6)) (q (ReplayFast.packedGroup 6 0x36408ec5a3008203dc1f983e107320e4c1cb83e90b5e182c51886910e22073408e9317108231743bc90950cc6323208ec04101ee1c442c482ff18ba098412b866281b3168c03583f307e20f841c9800d04de035e024842280ef0954036c61b1322186c351899880d701ac0b4806d00ee314446f8a0113fa01041f883e10726035a03bc06b13fa01dc5078679141604740368169008203dc3a583f307320e4c1cb83e9072a325c7cd86b111be219443886c9110242fc06c8a13028626f484a8a171d1a261c3368fb925be47ac1a78e4100ce24220a1ca13008203dc3a583f307e20b64371877f13ba0af432a40d980da05a40208393192e237c07b8399072e451436b87851efa26f43ae89dc80ef01b40b4806b13fa01041f883e1072601dc5008c5111be035e06b86d11426134c2598fb081af280402080f70726285c3cb89ff10ea13947d940779416010407b874b0f0e1dec3c089dd142e284c1a1807720fa24dc0a18a070c2a16b496f888501ae03620a1c5b90d6d01de02080f70f02284c3bd8a170d961e1c4ee834314160fcc1f0839307d2181450185ef00ee3f240a18645130e18ac30c8fce8287285c505804107e60e4c1f48a070c4a037e30a8fce80ef282c2d1807680db197c32c806d08ae1a2c0a140778b4a1adc503406d941e01b415b89a10d2a1a640a1406d9416047450786590ce605a403589fd008203dc3a583930d6a219c7da80df1d2201dc5098143101a159c2b789a11f6e3d6413485d50dd201b20a1ca13141601041f983e10726181450185ef1f6d037e02080f70e96283c33986b50726282c08e8fb510ce206c436884300d627f41cb8011072a025c22d86530886050c4ff8a13090a4d1c06f80b314021a6427982d30bad050e08e867300821a4450185530be2257a08eca0f06da46d203bc6590cbe010407b839300261a4462e84ef140626844af81d518e901b602080f70e96035c922406b80d61a5c346806c80d701ac0b4804101ee0fcc1c9811d23b601dc7db411d80d60e641cb8143212a26f402080f702d2314446f86ff14260e4c23980970e960fc41f0811d0efa1dec4ee8e9d13421a049f3414382d2314446f81430d6e168c0b285b902390596035804101ee1bfc50986c902d212b43a5806d140601dc0b2867d126e1bcc43d87e90382155a0a1ca1707e60fa450386251416185402080f700d605a462888df0dfe284c1f983e10726035c3058fce823b05a40358c5111be04740a14169941601041f9839307d21aa43539317140e285c0a9c615194d050e5078a0b095a010407b874b0d921bfc50986750de621ec4348879126e0db435992650586268417a88a0823b1a5c035804101ee0e4c628811d0dfe326446f411d9416284c06bc5f312bd01b60358041072601b406b818f194201da06bc06d00d617343548077808203dc5018a0b0bde284c34986ff18a2237a036c06b008203dc1f991db264501ae02083f307c20e4c18a844100c718143a18fb6808301b4020804901ad010606b827100da018c0358041023a0e5406b87910c1e01242e583fc80db076403b816900d6010408e81430d761e3403681c307c20fcc03186050fae0fc41ca8fe11966237c0a987350e66134c802900f2002105c24881ed00ea39520f6c3951fc201748fd87a483b30104035811d02d21e3406b806d038601dc0a186bb07c20fcc03186050fae0fc41ca890d00e2314446f873502a6134c7f09001200a39547fb850d188d054e1cc806b0082047403b81430d760e5c0b4878d212a070c1f083f300c618143eb83f1072600341f4846d08e63a7492381531f2105a606b839507c20fcc031806b0c0a070c7f0850b00da10fc48680711fee311c72a406d838601dc0358041023a050c35d83e107e6018c30287d707e20e641c98397001a0fa41ca816300da05a43c6909503b212140f681fd129224bc40f893905ee32ec2368473248e3e420f6c1ed03b205a40e1806b00820f841f980630c0a2794273900483fb0ae40f680bf03b20e640358041023a01dc0a186bb072e05a43c6909501ae16fc0e187d70e96314446f86c903fa097410382f7047e195433e87e6847f0d04031806b008204743a5837314b5081e1a0806b008204743a5837314e507f61a080bf07c20fcc031806b0c0a010408e874b138a272c2738cb906e507b603b806b008204740a18397072a076424283990d7605a43c6909500c628dc4f08a3f127628cc4e0834105721ec20ecc04100d604740b4878d02c601dc0a186bb0fae0fc41cb83e9072a140439a8489053e237a0b4c06b008204740a1877b00da058c0e180770d760f841f980630c0a0fc41c9839707d205a423c8509200a13b4516846d0a523cba0b4c50b00ee01ac020811d02861aec1c98397072a07b42908525090a21ca036c16903b2142c03681ed872a0f841f9806300d618140e18fe101ae24340388ff71caa48bc0f641d982d2114c03583f107c2134c020811d0f1a070c03b81430d760fcc03186050fae0e5c1ca90011966237c39a8485147e12cc517416982c6070c03b806b008204740a186bb07c20fcc03186050e960fc41cc839707d2004423c80bf1962076406b878d0a0216fc84a90050232207c2738ee913ca291c0b4837283b307f4256847902c6070c0358041023a050c1f083f300c618141f883e90ef6) (ReplayFast.packedGroup 6 0xe4c1f48255070e18ac7c88fcf045625cc4bf8619129d027e162839300823d7411280f707e20f841cc839518861dfc9438f91241208ac2698963013e25a2008c077001a173c02080f707320e54008878a80ef004c0e8800d0b9e290c02080f707e60e641c9839707d20e5403b80d519463e7c7ae9145038a149c14b85a10c5647ac1268e4681ab003452185cf00ee004c0e885a3008203dc3a58399072e0e5406a825f09de1a5429591450d921b5c1418045052e0b2426b81490b42225c4b1897712fe256c308854d067a20e206ac00d1486004c0e88041072607140aa8153190a035446f86d70cc605244ab82fb1182069477a40d5802607440e2815305de19cc06a800d0b4609540a48977124a187c4a74077808203dc1cc8395130900466218258801b010407b839907260e54006826f10b6004403b8ca101f21d0c2cc86b70e6613ba04fc4b31f8101de003896f14da063c00880d90dd5011612f804101ee07d43c8401180820e4c0c78fc8800f001c8c6801104be010407b8393000e03ec3888c5d05363284293856b1ebd00460038045013e00442c3804101ee0fcc1c983e90e12076462e921f262e329c03b9168802301ac00884d7013602ca04fd18d000d011600380fb008203dc1f08393072e01146378e9518e2156a022c00707e60f84305804511fe027c035895312c602745988896800f01041c980071f6d011600380410726035c0228fb701f7047407d40d780d601041c98011016a02bc04d8fb7008203dc1f883e107260e5c0cf846d0e1e1362022c00700820e4c02280d71d2e01041c983e107e603dc6378c7118ba18142b58e7b003633cc03c93ac81af0e4c00380411f6e0e4c1cb80d7032611cc0cfc3f307c21a4c34b86048327067c11640d7808203dc035809b008e463437e87091fae2cac8b488de808b01ac1c983950352001c1c980411f92327c07b8ca118ba0fcc1f080d7008a181206bc393072a0f340354007813e25cc06b806b07260e5400385c900920f4a003c0d70bda064c4be81bd0b5e027c035800704aa25dc49280df03ba07849dd86c30f8e135c04d887112c6153444b40078026001c2c381f301ae17b40c9897d037a027c02080f70e9625dc49280df129e096416081dd03c2185c2e0837d071a25fc0e187bf055a02e41a641938b5e027c035804101ee1d2c0c9842f087e1e4412a8977124a253c16081dd0b15064e0358393072a4a9c2d7809f12ee25ec3418924808b01ac21f804107e20f841c9801109b202bc02281931f61035e3a180d7013e25ca0fac695243e1b0a06bc5ed01ae185430b80fb013e161c4bf894f0d4e1b4412984ef0b9e03e206bc0fb0bda161c02080f707e60e4c1f481c303ea3f2c42087330c5213bc12980f8801b01ac1f983f107c20e4c00680d683eb161c2e7804107e60e4c1f48fb903db094c31441d980820e4c64b41c380820fcc1c983e91ea905a6035804101ee0e4c64a843f22d1027e04f8f5f02d21bb40df414980820e4c1198149045e3d320a4c3e100820e4ca0b8059029208bc87841bf80824c8a0b4c09f01f63d7c2c3804101ee0e641c9839701b2173c0b48ca3194a45147c8822b041e3d720b4c20f046608bc0a9c04101ee0e641c98397190a3d34643914481f7161c3a640d980d6010407b83990726004c1cb83951942327c7e491451f0208ec11b8ddb1ed20c8403f83d0813f0fcc1f080d90c16036404f81f5008203dc1c983970dfa03ec2d792b50ad632849b140fb82ca010407b87110dfa0fcc1c9839707d228c40b4910503c20a6c98b8ca7190e149c0df88b70c2a26d206cc0d901f5050e02080f707c20e641c98397228a0cb46528059046a317a07dc0fb013e07d406f8587008203dc1f9839907260e5c1f48a79028607843128a890c2a329c8a28f84828701ac02080f707260dc47c883870f2210fc4ba8f1881f703ec04f81f501be09bc035804101ee0e4c06c8a7902861cac1b88ca5196e09547e786171325050e06c8a79013e07d406f858700820fcc1c983e903c21894544861504663f3a06cc09f01f606f406c81dd008203dc3a587ee81f7036404f8399072625f45af8583103a19cc07d82ef04ce2aa483b40fb82a6050c07d415380820e4c1b890871361050e0fa804101ee1d2c81882c1063226cc43885f3217e3e441c381f70e6103ee02080f70e9629e481789ae81bf0e641c9865f256a160a04fc06b00820fcc1cc83930286054c07d809f0cbe327c2a585c92569027e0a980fb00d6010407b809f0b92347c21f851a813f054c07d814300d6010407b874b07320e4c4a28949128e17cc06f8f910386160c40e86971256171c49c9245013a027c3668893117a24bc04d831d0f21070e4a280fb129217cc06f804107263294137806b01ee1d2c53b8cb7101a3f3c3648617067e249c12a893281bf01041c9894501f625242f98ca504de01ac07b8399072e0c4c180892b125e1a6440e9095196e037c4a540fb8b0e01ac02080f707e60e641c9839707d203ec4be85c9256a25140f08625129618546538fcf228a07061198f8482a7050c035804101ee0fcc1f083930c16054c2e48c9f194231720a9c3f307c2182c0b28153256a05a20a9c9450b0e010407b83f307260fa40f08c5d0c4a054c4a5416980820e4c1158c8482cb010407b8711072632346478c5c8287))) (q (q (ReplayFast.packedGroup 6 0x7a482287a50c7e468c6bc8f3284e70704138c0211df107ce0e18099278207040f98e25181e3cc2137cc330c1900ae35486a50ba5001e003802a84db001c300426b800e1272066c007019909a600386d884cf001c37b4261800e246a11fc007162d030600380c08477001c47d41e5800e079211cc00720ad08be003848a845b001c915422b800e318a019c007006508960038c64840f001c97941ff800e4b1a0fec00724e907ee003905283ef001c81b41f5800e0fea00ac007002907ce90b8f2e83d71cdc29741e98202302475f41e19b8e3cf20eec09126c5070e0e18f1083b3090c2ef861c838b4adc91441c3804607060db8da8837f1fec1cd419f8c7a067a0dbc079013106a693192951199067e21a8811032744bc58141038206203a0c7c5e106650606248850d097d026604c8d1482d308e411b8da282a3058c23c805d22320eaa0a1c6a9238903de2f0842d27d24c5c2c680f6823f275479740fd823e2e0a06fc22b01bd03c627383aa8133006c04c40d780de389204cc0171b52026406b80f10c7a3cb206bc143080e016404c8f1d007a10bc078902d102244bc07e80d7265e49e40a885490bba17e411980191ccd03f607881431e3a40b4408912f081e00f49358b03092a063c95440d79e3a02640a1840700de016406b80f101fa103c816880f0ffa0eac23c8811085e389c5d785dd24d6058c24784eb1e6a10ac3ef88270a1103f608d840f01fa05446e0813907b903c60a180f101ae05969128f2e81af026478e80d702ca05a431e86331e8d05a678e80990286101c02c80d702ca103c8168811225e05a496181810a9217740c985f91e7608cc9978f0c832744bc581926b1e1a12540c7c13f1d7d060604c8143007a10bc93c4169a05a203c7a380fd02a204e48108f3682cb3d149618f4a81af026407880d7028503f600c8e7481e303c400b8da081e302647b481431e3a103c01e842f01e201bc71080fd1dfe18f44458baf261620440038eff080e013c935848f09d63bf421583fb0bce49e48d983d51b1903f6203804f18ee31ec8e3921d1752046c77e816501fa3bea0b2d21d02364b5c5c441538ef24b22078d2c31e01026604c803d085e4f040434099800e050c78e840f007a31ec027840702a63be403789d1041e15c402c843d01e247b44bc917d013227b40b28a4304b208f479786331e62092c712932b0f4e1e8c400880f12260eac219858708f2142c2e782cb0f6e48640f4813f0f1a034c39b818682cb096411e92cf1c4905563d187fd265642ec4894153828615a490e9297237e178c77c89d1041e4ff49f187b710d64c4a0a4c1810061050e00e8f10823b05ac24987bd104611ea07ec49111ee143470f40fb89324aca07cc007080a471c9658051049a10b49f4905717524bcc8599255054e0a5c15084a7001903de00385e1085a01442048e0d23c9037e121827d235503666c9809f26d5035e01e842f278903560e881d7036e1a6c33840bd800e022c00a409f83ce16f4859409b89a64a6430540998a0e26044bc40778bc647e45ae406d8d2e4602035c2c7039a2992031c76f04d9011600381eb03e20052020c5b92165004e5a7905f169500465a590b3169d00360c48030800f001c02080f7001a1e0c008800703fe010407b86a500d60e641c98013072e07648a280450b96193c3318f7c808b010407b800707e600441f086090eea0e4c35b8841008a3f247e7809904a601b2022c007008203dc3ba88410d6e00441c98013008a0744129806d013e3f2c4b9896f0b4a25b2022c007008203dc3ba884107e600441f0860903fe0e4c90181490cc625cc7c2862f1f010046003868903fe1a94035804101ee07ec37e816509de198a006c00d000e01ac02083f307c20e4c2e28062801b11a4035400780d60fcc1f08393072a003403b8007002210fc30285bb0799004603b804500821e4407b400780ee011402080f70f22001c538804513d60af403b8a730cea00342f6804101ee1d2c1f983e10c0a1f5c3c586b510ce202c008880d0d921b7434f86f48023011402080f700ee01ac3c583e107e60034302843f07260e5400883cc80ef0114006800702ca01dc4f5809b04be09844d582f11395026e00380770136291c006804101ee1c241f8839307d2317490f86ab229a29d451a84e51939026e003807714e201144f582bd001a010407b870f00d60e4c1ca850b0136135c3bb8a6d115631445108a7518ba1aac64981c302d2326c51a84190c2618dc05e8821117e4c1203bc00d0082035407b4045801a010407b804500ee0356354880880ef010407b80450ef2003412a806d03b2070c62e4045a31a0032008c00d0bda001c035804101ee1d2c1cc83970b46159c2dd909514e229cc4d589cb0d9a0bf4922400d800e01ac00680110b921ed4536896f14b617c40df4011801a001c0358013002216ec06f8a6d128625bc03b85f314e607844be81cf0286027c12a801101be001c006806b0b7625bc536894300ee17cc539801312fa073c0a181e114ea1a4453889eb008a135c510865106160bcc47289cb099e2e1a04fc3f307d21894020839300da070203bc06b0b7625bc02080f707260e546528f9f00ee32dc7e794131c8e1ea44db407780820e4c40e80fd1eb9004600680410726004c2e781d100ee1d0c7ae81c50022027c02080f707e6) (ReplayFast.packedGroup 6 0xbf40e1416b83be05ac18c88cd1aa1077e05f82cf058e4ab41548c5104de0c6416c840f085e0ea493187a71002077a163c40f058e10cc154816b18a20c646ac82cd1ad50b1e15482cf017e3144137831905b2103c21783a91022203c3fe81df936e161c16381df1aad0b1e8eb8577114e10141ea846308d6083c95142a9817e007c16341c3817e203c3d1801f059e05ac18c92631a0105ae05f826f06320b6421783a902d6007c172416b85fe18441678319017e103c0e1888b0552007c16380ff05fa1e943ff830f02d50bf611a80ff00ae046c9dc8d068553103c0e184330a160b3c18c87990f360c0c17e41c385fe0b3c05f8319081e204440787a324da058c00f81c30f3608d407f926b00ae123c08d91611a0d070e408879b05fe0b3c18c80bf081e33e408382350bba33bc02b82a90236070c67d42ff85b209bc91282fe83bf041c0ef80531a1d0bfe18c8d4e859b09bc18c82d9085e0ea428982cc85fb0c3c6a542e5a7960b1a111c053044508a68cd8c510aee465c141820f27aa46fa0efc79b003e33fc62b81071a1e088c0ef8f908447022c6288279045244a42b292ec820f1ee43cd8125092a4a2402b8223020d0b3620288a70aee0e8c231846b18a6354c6a889710ab219c2164cd07024a3422163c31919ed09be163831904de34da163c017017d0ad60398ce884df008c05f424184f2051405742299f0e469c541412b9d1604ac7ca41df825e0a020ecc8a708d6118c90784050aee09ba0d4cb1b15cd05562338ffd25164ba20a8c00b00be073a05fc2b5035205542f682fd017e054481681d9062e08a20ecc1d9058d054605f82fd03b206a41d48099056a203c3d187fd24da4cf40b18479232237ea05fc2fd03b205542f681a9056a103c05f902d08660b1c28582290856054205fc2b51bf206a40aa82fd03b218442ee840f1022203c94487a30ffa077c8d1926d267a18f412080be83b3055415a840f05ca35d4187926b03b24cec40787a30ffa49b4275933c83b3138c2708314831f1cec8614155864e007415a82fd02aa07646ff803d18a206a41d4809905b20ad421792250bc21024a0391c3238e4b2c6ef8ddb07a215d42b187030c8228240b28dd905fe203c218415585fa0ad46ff81a905b20ad420792250bc2375c0aa8dd9031e10ac28991332609055615a8c5f0bc20b64207830f0a1a124447b880f0f460554899926d23be0f7c1f589652396058c6ca88070da2099408d811283b306a41d4809905b20ad46ff92250102333a08ec50d097502fe05f85dd24d64a2426e811c83530b240ec9413059a0ad40d48d7485ef04d417081148507117c45341d985920b9416c833d0ad60bdc19f803d0506083c9e18343003a0b642b582b5085e0ea46ef8639207207621a1c2b5003a35c2141c2d90ad631441078a4305050cfe16c856b056a103c41993c3198e3374931863926510bde16c833d0ad60b941d48099067e0bdc8e592b705fa007415a840f1bae498c2ef87a50f4e1e8c15492891002203c6ec8d9507564cec0b890ca85ef0ad419f8081199e335466382b5081e498c2ef87a505524a2466b8ccb004e0bda19fc2d90ad631441d48405114e4ff410791c310d6290c2f285e30b42469c2e7921910c61eda19ec2b527910a7e2f2829e866701147ba418f9bb2063c6ef4327856a334c18cc3a905a50c5e3fa80fb02c611e418acfeb24d90c3e20787a50ffe2044a1442dd85ba394a04dc4050e1e14a475589c901350c2e2b9856125cd0c1e2f0940712b23e4a17ac91509b50b6615a82d905ea36fa114c2291bfd0c0e21587f286031dc45d942ff856a1e8c0aa926d23be42bc0b18f071b2903c63d187fd01e249b217ac01b05e901f603e8e0685fb0ea404c82b505f701cc6ba42f79166332217ac3a905b2026415a808119a50b6601083a90132005c0408d24859f0ea416782d885cb0ea416742dd80e2352216cc3a919d20b4e0408098859f01cc04c42cd856a37fa164c2b51c010b1e15a8dfa858717847f642c19faa3fb215fc49f23710af6248850d22f24d820efc7a30ffa05aa081c10311ed05ae93691a3136e4cf41a581df017e05ac95d87bc829f053c28340b7816e49ea15cc18f05121c8215ac3a9056301ec04c42ab87c60f7c39f81750a110aa651288f6851310ac144429f894607d2147c6a70116457484c90951506111c969428d86c649f2145c05b010d0a2625185e903e909f64568d4a84e70aac1528185229d08a631f8e0283f74efc71941e9827e2fda0e1c811101e1f2c3d1822924da0b6491041518e6e0ccc1fa91bd02a214120e0c0791bf106de215820702cb10ac98b905503e9026678e81c10386103c0db8c7b013201c41398da91e5a0a24912828b04fa100c8cd81650c7a222c5d7930b102208d4080926b03d2397c00f8ebf09d631b4739811b24ce024c0fd41658386070404c827300e2059414442818462015a13ec40f1e5e18f44458811225e0a0413e428b881e38ac31e888b046a204472f8101003e046c75f93b91c310a267968e2510063cc2141c403114e15dc22f92990c1a1c0c06a4281846a49ac84784b11cbd09f60f4801f1ce107ce38292ca838307cc0e180990792086c968921700e20704139857127b24d541d285d707be1a34797827d003e39ba13ec97118f64f3423186711c4a103c7948f050bba)) (q (ReplayFast.packedGroup 6 0x1bc247807b1b1a0bf41d88629047a337c99587a510563ca468b84be875310343048c51059e04cc0148d108713109c1268389224e49f41b192c8874729fc90d423998a208e21cccb711d3d0e5e24c867108fe451c228845f07ad08e621385e1262e3acc204805127d2093451e8389047201cc2ca912724fa126c11291e506c615cc1cac189019e2b1a1b5c02506d60e54692439389221434213824d224e49f40b1872907250e561b580171b7d0e2621383888727104427884328713093411c912709f649f21bec4fd158d0dae010836a86e336b439b8db486db4b34219436b80360094669410982123f721acc1670a1a4a4a084c2c31fc9009603880811e4201e4084802300490426012808100523682012c10906b2020477c8f1124a200947374109a70202040848c5101020dac788837106b10dae1b6808106b236a47888c51084e178420283c1282230e42cf8eb906d50db60408ef900520db4040835918a23c441b8c427005e101444a8919078215848a38c3903e601b21b6c08118a20d6421385e106da31dc77d8da11dfa3bcc286812f06e2008c77a43718922101444a836908a63afc58f84bc86db00a46288359084e02042f0836d092e31e41b48f131e0604bc6d2436d86b202047888427005e0f048a1914724a608bc1b5c3c118a2109c2f0931706d205744684369880a0b3c48c4359801a0b4c7e9434985fa12ac2258b22868f05cc4e6433f96460ab2193c4270bc24c5c10f81730906165431189cd0a1200241f18eab0e2e0cf218ccde100463e6a18bd0b30c4d0c56286849122f64d820dbc265036d0c3e1c288630e2207344b285e110c61c4460d833906621ccc52e411d902220ac08e430b8bc210ac12281f485b7298475b41ff8856092c0ff42c78c52189c1f78739057f033415641ff8a8225320efd193012200520dbc409026e0afa07ec3890a5903c63888c3a80eb181c95b9290801b178405f8c51001a013c037840d238e4b2c34880fd26b201ec2b18075265e06dc4c1913f1f1603c471140fd801a10340378079009e02fc2f080fd00ea01ec4ac898303fe44fc7c580f11c62006c67340f1817e03c207ed297017e3e8c07e800d00f2007405f8d1281fb01ec00640f19d7e3c9407e8e6c801b02fc6f6800d244a0b1a073c3470231003605f8ded001a17844ac8075252e0b1a006c1df01ce01d4006805318a202fc2f080f1061610142b493f31c9e093421693e90472050c103858d094e19c434983a681e3039c078800c859b10ac252927d2132223a078c0bf1f160b1c4aa80f1025e3fca078c05700ea17849f986e5080a08b405f87990f3a41647fa841b017e3fcc24880f1097d0b1e05f80231f45039e05f8ded001a02fc18580170042039c4878d22801b0b1c00681df00ea17848df830a81ef1b448e0400d817e003407b82db06920b3216dc5e1081207fc05f8f8b02460c5449682da861702fc18b42db875202040a383cf11a103de05f833f06d1039e010801f1cfd003605f8f8b01ce3af407b83a918a2102405f85e1061e388c126842d27d201c411c830b262e49f441682db098e18140b590b3054e0a5c00640f7817e3e2c0738ebd18a203dc05f8e23061f02fc5c18f248617102411c85e1064e181426183a685b73e2c1e882db15b9039e05f830b00e63b7462880bf07520c3c1ac8d7318d60c64073926886b302fc6f680bf1f16048c5c18ff4861f02fc1b580bf06d202fc7c58123170600847b1430b98a202fc07b830b253e0c3c1ac8edc861f0c3c6b94359817e3e2c0ef80bf02462e0c1ac430b817e3b742f091bf18a203dc20492cb210202fc1b480bf1f16255409190df017e0c2c1b5cd73003e386a1b4cdbd004a3612185c0bf22be0c2a1acc0231f4d0c2e1858df0869f049c6cb434d851244148e3434b8eda2baa185c11b02962e0c6cb40e781ce051c9cc846722ae1214185433d85120592163c0bf1db90a2e2878df680eb02fc1d48075058e0a2c9e28021002e348a18ac0211ded0b1e03a83a9067a4f1405f82c7017e3bdc05f8314858f01ec163434380423da219fc01f017e008473f428b810202fc790407580ea0a2c15cc0bf0046005c69a428b868601d605f833d00ea01ec6e980bf003a334203ac3a9067a0f4419f807500b602fc145804f081a4b6460891c725961a4415c81871e4a3afc7c5908116590d260408da6867f0cfc05f8023003e3a3a1a1c08106850d1e84c927c868702fc0118f0e867f0cf419f807b017e3c3c05f8027003a33d219fc0bf1ba6009c6c2433d817e01e46f64327885a09342f09317080a4fa40288ba9059e05ac85982a7052e01cc00640f9880a471a03ac07518a202fc1d480f91c9d0c5e0118316863302fc187431780423d5a18ac01b1a2503662fe80d8861f008c71f407580ea02fc0118e3f00e63c3a181c279269d0bfe5d18ba50ee22e82172ca5905c90bf62558545089e0052172cb61095619742c040bd80a602f216cc77725910b3e029925703e90b3605f82c799a2006c6de42a981664f4c05b426f95722ad42d88aba83bf02fc6f640f9a7d201cc35480f880eb01d405f8d7500fe01ec7114075817e01cc03a806f1b4d06fe22a81be82d70a84859894c817f02fc00b816a8387303c6b3416b84de0c6416c842f075205ac9e582a882d7103c05f8319059e077c0b588110f36) (ReplayFast.packedGroup 6 0xdf600e8cdc86db2bdc562830d15c50dae5f583cb17d215543b08bf086930a541548c1d0373073430341198f6e014c21385e1262e4894a06828f0aea00cc53f90d104da06e40c881a70232456484c8bed1f76008c70141b980a6109c13685e1262e48947518117022619a484c819d236e18943c48bed076206e4801428f819e064403a40e78096109c2f0931718a20094a0682dd05c615d453f80e7004a109c628804b05c60b7402985e1262e0a3c189c20b22fe07da147c5e1004a50346288427262e012c171857514fe0b741478133244a0dac012842718a2012c1718053281a178498b857514fe09b416e828f010248940c881a7034a04648ac834886130c241898bc3060a2f921a4c36d059f0d241678e0500463ef21b6c3d706d90c4e189830d17610c265b78b9506122df21b6cbb717020c4c601436b9f1e10440c881a7034a063408c915904b23e4c11e851106d90b8e16e85e1262e181c95b81d702da039e125816f01cd05b6785884502d90b762f09317001e023c04981cf03aa4d8c1058f0b255e37ca147c04b004a014c09984270bc24c5c6289225281a033c2ba8a7f04da3a8c9b681170226426417181631f2e18ac852823d071606748ac81c506220e7c14782dd069314442868fc30046381a16ec2cf04623812167c5131c16008c7e3428f96160c4c56a41c59f1e3e4c2088511031a4c7c3d19304831b38e40118d6e817b109c2f0931718a20094912940d011604c416780cf049605bc2ba828f24f9012e09984270bc24c5c6288025281a02f459b8161009606042ba8a7f050a3a8c14c8ec10cd2045424390990a5e2a9479541818c0e033c60e820b23d9033e0e28606809702f40b08b370266109c2f0931718a20094a0681bd010e00f41069367039e0aa40eb800f0aea29fc0898ec1035e063402580b901860eb429786c51d862bec5488ad5013a1eba05ec053084e178498b8c51004a503404587f106920d34017820d075a0aa405e827f04ee054c0198a7f055a046c056860700ea1b940b180cf23de19c4368862b047a3cac20884331022203c41587a303024c7c16e40bd884e009410682a9005e02f4029808b0fe2178498b8c5106d60e4a154c24b05510dae0129225041a503462884270bc24c5c0eb857514fe0dac08d854906f90e4e8c4936522b50df61d6845306fa1044456843310221fdc1cd8f1286cf0d9c6248b7886fb36b40118f1486d7022c32b80b4869b04cc043434982664fba172c3d7035d0b3e0458c5102a602d405783d720fe0edc00280371e16073a154d27d06ae0962123d18f006506be21385e1262e05dc125828c82ef29440b2d17f228d054e045805304fe09dc53f925f245245fc019860682670094912842700e201cc126912724fa0d8c0998395004a109c126927d224e01c4912837c819b0934893842724fa0094039807100a248941be83630312033454b81cb038e181c0a9825882670094213824d24fa42648938363048e01cc2f0931718a205f48c58177041609641c69349035e362429992c902660aa459b816102ca07845cd42a9804a091c21385e1262e314412691272316082c12c838d24fa0d8c039934902ee36240be8745244a41bc1544133849a449c213927d06c605f4964824700e601c42f093171f1e3e4c0b28133072634c20b2cb3702c2010a099c08b015e0aa408d8453115a005c6e7402998a200a2012c02506d601ec79040f9967a2d141828b40804b0f741b58c51004a00a6027840d2436109c11585e125964c5ca038f7f0b2a506a012c36b004a003401480f925b204cc69080191cf904ce014836b01f2013c206921b091e4b64628807b238e4b2c1a481650a921b9490e811b069903e607c83dc820b1b8417340f998a20dac185836b009e103490d848f0052314407c80e9047a041490e92cb02361b9403d8f2907c212fc41490590f4620549958e36820b013c206921b006a0f241d540f986d6013c206921b091e109c0148c510bc204cc07c850702360b947a88c8b1ede0b3c765806f1c6a477c0b381050f490b9609983d306d6141c21380f9081a00a462885e100f64c5c16782e502b50f862868efc826700a4099836a85cb48746088e211dfa046c0818ebe8267013c206921b091e48748e392cb0236152417286e5182204cc1a6cefb1dea06fc732402987ba31441f083e906d600a420685e1009e10ac0fa84a1262e0d321f4c36b02cb10342f0804f085607d425091c7262e029a014c36b081a178402783e1085607d4144802918a20094965871702ca165431284f907ae0ed21f0c3dd06d600a46288349809e103490d8427284217840f991c725964c5ca0d87170b2216542c08a7f0ce2111c1a483b11b190c2e20685e1009e10ac0fa8289262e0c2a08ec11d11ed0f76158836a80530dac01482b087a701bc1b543cfa132078c17343c9809e103490d84a709523a9c88292b6875305d439f850286170c2c1d443c787ae451a1a4c42706910eb6795850d1e510eae21385910c920ef436d8bf2875318248708eaa85fb2ae41378aab155a2aec3b78ef080530dac012801b18a2487408d804f084e178498b840d24363aac10386090d221c84185806f075200a417e8d3b19ca34e40818d0485fb013c206921b18a2109c2f093171d56081c30486910e420c2c255844b1646111c90e811b0dca)))) (q (q (q (ReplayFast.packedGroup 6 0x39c0af8ecf02ea02243f8815d055905d6125817506c90576070834681cf03dc02580250c0e42048e383e7256e027421385e1262e4894073869504de0d3439387b721a23074105810b04b20d9c1e4826105fa0a040ce815c86cf1cdc291878e869b31442138ecf01121fc40cc8173233d039e07b804b004a181c840809d0102109c2f0931718a2489497681d70416039c3938195219a091c1bd833b9e160ade2418074848f27d47c983d705f9065612982c281cf4bb40ea91a907ae1a4c07340f7809600943039081013a0204912842701ee057c393834d048e0cec125837b24fa27d439c836f1f26065432080ee832b2b2c58c8ad7161e2ba415b8194869b1c9c0af87b7183a082c085830d861a008c00b8d3c861b362c0138dda85fb2bcc571876f15e9091e02580f7004a181c84092b70266109c2f0931718a250340eb82471e150b9662887090dfa09fe338848100e9091e393815f084e178498b825304ae49f44fa86d125923e3c3848671012212042288453115a3a246e78ed116e238f207bc0250c0e0274213824704fe092c137927d034207548c4873901ed09fe12380251d9e471c1f38607013a020421385e1262e3144912940d011245fc3f881fd055a03840c880d309020f5c172918904fe071c9cf867116961b4437e83c917aa06940d3900917fd0b963498e1c859b402461a8c310eb22f82123c0250c0e109c91280c304de091a093c1271b3d0a3e208816303360474684828f059a10cc2888eef0246381a166c80f0f46007420f8e42851f3e4c71e900900c109be125927d0e724302123c025084e489476791c707ce027404085e1262e314404481990fe20b92085c10b04dd05b658487551619057617e810b07922c6c8048ae88217042c2db911082172c642d98b108187410c085409d809604cc6288025244a503421385e1092e05740bf907b018605b42ba809d069a00bc106846f048e48140e7911f0f6e4854868923504b208b419e803307c602548258280848f109c2f09317001e002c19e83e30c064184833409d804a05b42ba80c30096109c099817f20f6057424b9225010e091c106809c848f43441d6852f15ce2b7c56482f317ed08b647588e7117616dc337409d830e41ec0ae8497013a011c622803f0cdd027601e81bd075a11bc2978afb15222b54553809d0d0e41320b6c0c30266012c012822d048e05b401291c707ce4adc30385e122fa075c87a869503060964043923505021cdc1304281884e18941d78508848f0094303842702fe3144912911f030a307415381d7035e08341eb422d830e057424b83ad0a5e03ae4618aa68187012c0128427026605fc83d815d092e178498b8c51244a08b404482470186021c017820d01d618b40cc812b255e002c8d040c3804a314421385e1262e05fc0449225223e35f48bf82a7043e030c54b81af0a86073401989a711d6239c45d85b71cee008c7da4247830e091a044c003001e022478581cf04ee0ab495791a0848f314404380eb03320eb429788da845b0094213813302fe012c0ae84970bc24c5c6289225238e3b3c30392b707ce08b43f88199055a058c0c38a510186150c229906f23820b0c8de823d0a162fdc1238df907b21eac98f8d6c848f008c123881907b24cec72142478f420a02116c089272106663f8812a82ff0094154816d841a021a095c2ad22fe20141db859307ad042e05792ed03ae02d4106907f00eb0f5c1db404b884e178498b8c51004a5034025822d094a01d4459898b02e2023c2ba8603019e0b7413287b721a21cec1b586250dc614247c9810b075e0db48ce8d8f025a381a067c171094a109c98b811322ba42640d38c22811f178498b860705c60d24147816d23d901d602584a5045a109c2f0931718a2009403a8161019e15d43018ea30e761b8c04782dd021a1edc8688c230f1614da047c025084e314403a8161019e014c099808f006600bc043408f804a012c04784270bc24c5c03a8161094a31440678ea30e7618ac116940d0cd206643018133244a021c12a812a82f308c41cf412b82c22cdc5fb836d073e011c1188df91baa361c22a8a8f061a2bfa067c0cf03020b7203ac0250096023c02984270bc24c5c628808b0fe201d4123802518a2109c2f0931700a6012c047808b0fe201d4189940d244a08b430185750a9204cc0e78087072641bc22983cf22ba05e409582550ff22abc5fb817f1cee37541cd87cf102637e45768db482ff008c7d88f1b01421bbc5ca8bd305f22f0a095cbf702330d9c5bc855f176a0be45e440e79c3a451a05ec08b02a63a8c83780b480eb022c7678074811f092c0bf82cc80eb4d4403a404b80a6109c2f0931718a20094912940d0096020405e80e70f6e0d2408c800f011e3c2c0e892050aea0e2c53f826d0256069c3c882cf072a286c32083cb981a005c73b4395872a008c00f8e98838b06349fb933a82570094213804b010202f4073834918a2178498b8119011e3c2c00792050716096411e8053281a07442ba8a7f04da099490a87b7026648941e587910366058c08681c50dc6188c1d58043162a19040958e7687570f241d58ab687970094628804b010202f407384270692046400785e1262e023c78581d100a650342ba8a7f04da48141c587b7033a045484c878b0a590f2670880231f990eae8ce83959bbe) (ReplayFast.packedGroup 6 0x6e63c687910e7245c20a9cbd502a5063684c81e320f5019e2f0852f155e1cdc033828082eb286c0ba8c370ede2f920c1cbc506022f020bac7690ece1d845f1415382ea054a0c0c5131bf2008c7d84179894641820bacbe7142230dc3a98be282bf1aac648415386123e4a096d4051776238c5e64129a68a02ca093c2f9178d043e18282f3175504363c8873323b9033e0678f8a81c3109c05b873f050102de1b1835f0c5502767c9808f811e049c703408f825e048c777404b884e009404e804b016e0aa413781b88097027401282450102012c21385e1262e3144912940d0f6e03840af8053011e15d40e690d114fe069c12c826d18321e440858bed0c4603de1eb8b4e811f4adc04740e180963e2c07b809d0f6e00941228081244a03840e681751831042e6fb80231f5d03de07b8def025a361207bc12f02523a7a070c7b70c0e060460e87270416038205bc09d004a0914040804b084e178498b8c51011209dc8bf80b701ee017c01940f798a2109c2f09317004a09dc8bf9225238e0f9c0fe81c707ae4e7c5a58c18816f314421385e1262e009404e827722fe489412280f7011202040258f8b281a054c058907b016e033c0858033031a43e447388c90dfa1b448838ee28217314421385e1262e009413b917f011248948e383e7002a071c070c10b1831033e924834f1bdd0276122804b1f16109c2f0931718a20094a06809d04960dec93e83630e72426439e873f13ea06840d380cf02be0b74171857522b9033e06790e117aa0c22067c607179e4d3a04ec025048a012c21385e1262e3144912940d01c2060c2ba809d02be014c16e8a7f243609b4067815f1f1606940c881a722ba0c248ac81c500463e947d3850f1f5d02760128f8b18a2109c086810f108a0274123410f9d5605e40878726848f21141b6838f13e905e6755836520f6043e16e8112821b3e2c0cd819d13ea211483d810d22b2043c184831102e205e40e2418381c20094122808100963e2c21385e1262e31449128607256e023c97681d7108a057c78589f5071e094493e82b72591038601282450102109c2f09317244a03842ba818281ef3bac07b418382ba314404481a5032206840c180b304163c2c8bf813281c309140129225084e178498b808102ba3144044860725da075c1008f0b01c24d3c3498191026509160258f2083cb3c3c0118da6838b37bc1458df0835f109c125817f051a449a0d1c0af1f45065612c824d010d063e02385b481cf29fc08940af804637b204ec25713e9012e21385e1262e3144012804b01ce02bc0af809d0146073413b82a922fe017c0f2409d815e039c04e8081084e063c125837b24fa069c39c873d0e7e43845ea83092551063e012804b015e057c073809d0102109c2f0931718a24894a068089032a0e2c0d1917f031d06560128c51084e178498b804b015e057c044922501ce15d404e8081281a060c105820122fe03840c7c0b320de06360368074830731442138259039e06440d08005245a02dc16b92af0267387406940b7a6e601d2057c09d004a109c05780b704960dec1a4927d213204ca05bc04b015e1c9c012922501ce027404080b7039a1edc1e5817587ae00fa05bc04b004a41ec05b80af0e4e039c2ba809d0102109c2f0931718a24894099838f0716221c8bf833b069904ce05b804b015e1c9c01280e70aea02740408133244a27d4077817504160654360824682eb009491284270bc24c5c6288259047a06349fb81c5082a142c21a86411f2614fc12291bd0dfa11fc9b140b7809602bc3938025244a039c2ba809d010204cc0ba81cd21a2060c1428259226e08f40d9850b07ae071456e8ac505e62b8a057c0e7013a109c2f0931718a2009491280af0396073413b82a922fe022400a90f9016e06bc93e82c3031d06be628842704924abc0b9812a816f0094073809d015e072c62884270bc24c5c0e682a9011209dc8bf801521f2489405b838f0356430c83780b0816f0094073809d015e072c62884270bc24c5c0e682a9011209dc8bf801521f21b949128081009604cc12c823d04924abc070812b100a02dc0d7819d077a114c4d389e30c461e3c1e48261051e302a057c0250102109c2f09317244a02bc0ae824b0e7e49f2130c89111cd05d60738025013a012c0999225084e02bc393826104960dec93e909913ea3e3c0c68175020622b476684551cb50986025809d01ce02bc39380250aea020409984270bc24c5c628922520f60b94130838b110e45fc1a681c91e16094493e92c921f20d1a1a6d225069a0db630190e1040e0d9e00581ce869b0d341b2cad1159a2afc560434d9f2603bc0218641156e4e1458c8623163909863938c5113ea3e3c7c9826103923c2c4b38a290182063407781750c82040c45685191cb50b96025802520f6027407380af010204cc21385e1262e3144912940d071e27d47c7834d04c2082c785917f05c90d3604e838f01ce0094040804b0266109c2f0931718a2489487c826104160724785917f068f099c03a426184b208f40c681c50a1a05d67448dcf16e23b42057c0250102109c2f0931718a248940ae824b24fa0dec39c90990e7a27d49b190e11f1e3e4c0468511015e0f5c0d6932082bb314404480af07ae03de01c80e081cf027402584270bc24c5c6288025238e181c1f3908101ee)) (q (ReplayFast.packedGroup 6 0x32401380370c06033408883870a6d04460d784270bc24c5c6288025032a04440e6808906720b740ac40cd98a2009421380cd24fa4e140e680e6819b0e1421385e1262e092c0d381ad06720c9c13a92ae8193109c2f09317009e103490d8289173a471a013c037000a109c2f0931718a20094912940d004e07cc8e393630aea11fc19e8001078d009e0128037000a314401381af084e178498b9225281a03243038c610e2e1c148bf867108fe0f1a064c025006e00146288027084e178498b80c906fe314412a80872542449a064c02518a2009c0d783e307ce109c2f09317032a04440e48f0b019202561338500804f0f8c21385e1262e5034013860718c21c5c382867108fe2c8c28083a922a5009e21385e1262e50342ba8603004e20c448182e104c9009e762838507c6109c98b8027070a109c39f873b05da19c419a847f03221402013c3e307ce109c61184ff0c4a064404a83b3019900160138037000a503c21385e103e60b4417440cd80660ce2013c037000a503c296800525961b9401b940f0712009c027921d00f6486c08d848f019a07847938f3d097e416440a933b1c5903360128c51084e178498b8005238e00dc0f99363004e013c90d848f2596487408d807b25b250342ba81c70dca1524a078389244a1afc066844f0bc2109ca0d8187059a4b2415481f70762230c59940cd807206fc031c50f1e4500e66e385111e69009e012940d084e178498b8c51000a471c2ba81c7259600dc0f9940f0072009c08d80630c56092c17680cd065e09e406540cd8bc2109c012940f238e4b2c08d80630c56092ca06931718a215d40e381f326c6278c90d844f02220b3449480cc80c74b2485791150551009e01284270bc24c5c6288005238e00dc0f99363281e48940138395011a018c12081451dd62f545774063811a109c2f0931718a2009491281af032a0444785800109020f1a013c039004a314421385e1262e00148e3803703e64d8c4f1921b089e0444013814500c5009e013827e8223109c2f0931718a200940d783130329018e0128c51084e178498b8005238e00dc0f993630072278c90d844f281e506c247940d0aea071c96586e50a920e249128063037e04440e2850f1dbe0e647284111888e113c2f084272836278c0129225059a4b2415481f707622e7c5fa4063a44a0b3c91289e3084e0b3496482a903ee0c341d88b968073009400291c70aea00dca0786be800b009401b84270bc200e438286030e22001419482d10c86075a002c03700721c44296803700721c445ea8004804f009c58c877115d1009e3b9834a800b00dc01c8711081a00142028395084e009401b80390e220774964840d06c21c5c2f0940d016e2534857860304be001420283e300c60cb408a827f0222009c0908bd1172208861108ba68243190409040278046009c6c541218046048213fcb09160e1dbc573406384b20bbc976807520520bfc6008bff17b2018c5fd425f90c2446c0eb41dd8bc200e4213862b1f2e4c5c01b86030e0a1c5c2028025281a31841258c5122fe09fc15640cd819a048400f8d7f1d3d033606585130a222bf485e8cd881972c146cf801f1cc500e620283e307ce009401b84270bc24c5c303803904be09d40e580cd063620948bf801503ba109c98b882522fe0e1c168866900ea032c24341dd8bc24c5c7cb86e303ba0ab2137c7330e724d8c8bf80150122113419f4177a73e1e2a066c025006e181c01c81cb039a09d412f84270bc24c5c20283e7019a09620aecbd918062edc99087dc8073009401b8607084e178498b8005081a0f9c628803902ba06bc1898f0b05ba02440ac9363066e0ce436e864282bb009401c820b006e181c0e48c51084e178498b840507ce039c31580cd87ae0332073c38506620d7436e80c2819b109c12592af22fe099c1db40c3870a0b6a01cc40507ae009401b88f3084e0aa462886070aea178498b8005080a1034a068039032a14bc1bf838702ee2f5402580e703762bba025c159063a457201cc607070a3adc1988135034e0bb436e878d17aa41740ba8394800b00dc0618145004a09e4202940d084e178498b80050e2e1c143018a1f1da64bb433883c7088a41b41814005880a0f5c01b80c3028a00941f383e3080a012c3038039004a15d421385e1262e101420683e7035e3144044831326d600141db819506fe05dc15680c70266150a061c025006e09e4061833707ce0f8c202804b281a109c2f08607019a15d47cb87f1011a4252061c037004a09e420284270c06030a066c4270bc24c5c01b802504f20ce419b835116e6109c0ae837f019a061c095404b84f2109c7a1808b02764b4c541925f0fe20f5c5a88a9720fe30e40bb919f26963b0201bc04b00f2012c03d8036837f3a847fd81bf1f4d09b60878bda806f0094136857500964874206804f281a109c2f092cb18a24c5c10381c70ce243840ad808d006e09dc019826f22fd00de012804f0aea103421392cb040e3144a0685e1262e19c490d844b0aee01d421385e1262e001401b81cf1e16094c39c927c84db4d5c025426196f62db41788b7483c307847934247875a3e2a122c427005e057c02691470392099c7c641fd801202ca0f5c79103d61e2a0f1c427005e057c02991b1038d034e24080d28147028c47941c780a60e8a0bbc03902ed) (ReplayFast.packedGroup 6 0x14d4a1586710012002c23b8307006e4abc90280e301a500de0058f4f02ae08b475f81231b69001e2138005000e08ac000815f00121024012940d238e4b2c62885750e060e5a014c409084e178457891c7262e2094a0385750722082c01b4007800e00140148239010d001e0038005004f10248e34007804e0014a038006806f503414982c51ffa0d9c9f54007800e00942bb80050812109c2f0837b07164b2c628917f0e064b241eb93631f2e451c24082ac800f001c01285750aee0014759940d084e00dc15182a5053a3ff49f5800107ae451c243866905d600942bb83d7009e1024a038575052a1b0415492cb039a00f426789f51f160c1c0778641141100f61eb89e3060e26ec4ae82f313b500de0128577000a3acc003802707ae501c82e8409281a109c2f092cb18a206343818f7f25924d8c000914709023c2c50489bb141a276c49a8a870b6e3bc2013c4270bc24c5a003caf1000b00942138037000a4764017815f000e02ec013803d041a17840eb8a1f23da43d418d846f14f605e492087ba807b218c29b803d004a29bc0128ed300f24adc0504027804a00dc0038027000a08340eb8a1f21ea181a013c005007a109c1548005004e00f61068024804f009400291d9000e00dc50f8ed308de080c213802f02be29bc15691ed03ae00f443180bb007214cc02386070e0a0cb452487bb243a4a3c0134047800e009401b8ed3084e50342408110807b009401b800710c601d2013c0690352301c8064007884e0014017815f004a001c013820d00cd009e0128005041a00dc0138375007900e60f0803900c63c9201ec025006e001ca078005256a2f542ba8027110e02ec299940d03c6109c017815f23b200f40de85e100f201c41bf81f32596061c168832b1f2e04ac23781bb15662c1c7618b0d16121d5406d4027804a00141068037000e503c05d8005084e41741548025281a15d40f18027256a109c017815f0bc24b2c3828a4926c63e5c1568481076e02440178071030e011c0694027805e109c14a937904ea002c16b802724361c14255844b2205019e2f092b5019a054454e4027839e0cc400582ed0dc2486a003c0250aea0014017803707ce0f8c3019141000e009c044853700ce1b1404bc38703d5019e0038005004e009401b83e707c6180c0179141011214dc39b85e105320a5413a838303d60b54122828100ce0322044c575281a1784078905d011206c404b81cd034e0ce204bc427005e057c0d381ad033a0ce419a804d050200cc84a80e109e6024419f4089842209d41c080ed05ad009e2f08427006e001400380250102009c052882509be00bc8a0840d07c60f9c0af91d905de0e1c12a862924fa165c39d82ad26c6120c0488501006611440b1846f01123c6c01183708113025c012820d081a00f40de80890172068c32080ae81732d645e08ba703b607e2057c40d25262b3a052c02f228210341f180a1884e00bc0af8025041a09640d792af0906442c10f4027804a00dc0028007010200bc8a08603081a15d4213815f23b2503414b829526f209d41bf80268113060405780a0809708845e8402786620ce40138393027643aa013c339066211bc9d3815918464c7484a4007806e001c01380fd0a5d009e05d80a50bc2109c0038825004a001401791410aea057c8ec803700e20834013827901124dac9b382ad0726038c0998f43030d009e0128037000a0294003838717aa01c405d85750d8a00bc8a08603081a0f8c1f3842702be4764a06846f004e0d5411f80f3001e072c063804b066e044c85781bb18822c045868afb154e1f245854027804a00148ec8037014a11bc003838717aa083405d85750d8a17842138825005e4504301840d02be003402682550c5249f45c28597075e42bc15680b91e423ccc013864118622d646148bd1174e1a74357844308fa09741a281db0fc10296003837f006d009e6108c24800f0094002802f2282180c1f183e70aea109c0af91d9006e029436280070a5a14bc3c58d8104de1ccc39c846f001e06d49b192370559001e0128005041a02ec0128037000a029430185750d8a1e445ea802f228210341f3842702be09640d792af000e031c0c780c0800f09641248071005e4504301842702be476400382791ef23d0c04490eb0165001e01791410c0610341f381210396009c003815900d203aa090c8f306620ce49d3815901a60b849b140bb81020012052c005010214bc01b8025000a02040388ec1042209643018275055e0a5c14c802f228210342ba842702be476417780a50e961e340dc8623077a38745c2812102ba2f8459d8bc116b22a8c61683410176096c1b94121824205761d681e4824304840ae85ad16b62d0c54a8b550d021d3a0aecaa1183e2efc6178b39096e0aea090cb470b5a2f7a052c037004a0014301827506624de410882ef084e17842f690af0c4a02942da804720ba0b5a052c02f037a0ebc91a906317aa057405286cb180504462f093170c0e1c5c55e40b7816e1cfc28440cd89422e62064ca4d030901d6430907303ad009e13a81cb057d00160028037004a503421385e1244a314498b802703e6471c9b1857508fe0cf40008074804f00940028c510192009c21385e1262e489401b940d019a218c3038c610e2e1c14338847f0a6e0aac1eb8164819b0f9c012800518a2))) (q (q (ReplayFast.packedGroup 6 0x1a4106808104aa086431485fd039d01a6003800d000a3144014802707da00941e8803d00ca095c5a540658bc2158c2ba8603067a283450490f30b5624d404f8a04800f009c6288029004a1784003820d010200fc8e581d7104a086201fc025041a009c0028c51005202449648219039e17f412a8626800f0094013800d000a314401485e107a200f400391cb00ca20941289194800f009c0028c510052024496480070073027c1288626800f00142f0800d18a200a401380912592306c1f78025007a0f441f6808700222d3c1c2838b036a07c41999205014600fc0038fdb025e3782013c03926ae009c01dd2250049009e01c80270072003400280250076083419081d70bfa2184425803c807700ec21585e1262e00940028c5100d201cc12693e9032a079c2a0820b029101a6002800d00ce0014012803907a2003401e806518a200a4854885f221a196c333872101b200ec21585e1262e08040ff8f0b0bfa471c1f392b70112021c0d382fd26da01a2044c42b010e05cc04a406583ae21845a5403b807600e49ab40499fb23fbc15e8fe88077001401d802500ca475c0448049232d02260128065001a00146288029114e114c3728fdb1fa604747ee40658072009c002803b004a08341e88039001a314401490a9007a14b45ea8bff180216c45fd4043881a182201dc039000a314401480250bc2471c12c91cb23da45f41f3824b259220d201cc00d000a314401480250bc2158c2bb85750c0600e419e80af007642a404f820d07a2283401e843b141100ee012800d000a31442b18575007202bc2bb825904920f340524039801a001401285770072083412c8249079a083403c8577014900e6006800518a200a4012857707a2019404490a9013e00e49f4803b099e4874043403b801a00146288029004a15dc1e88065011242a404f80390e064fa410085e100860a8c152816b049600ec1f7862703ee0d8c13288c31fca2ccc5978773166900e6299803917b22ff45ff8c010b561dbc7f8408980ca00942bb800507a200346288029032a09641258249216602244228f1f002221840188d2d003a3dea044c00d000a3144014806f0c062bc43cf85330072061c5a480c5166501960128005001a15dc03d83188087001404f92c904a6189a018c26101f209b42d68bcb05f22ee2014c0050bc200a421580b72596181c01283e700520014044873f0d4e00c439d936300ca025c2b184050856178412a86290bfa17fc0e78269079a48d2018d2cb0c0e02c40128005005210ac04b80890e7e1a9c204840d07aa475c363800d00e609349f4853721660a5c1c8803101b205f40ac80670376010a058c025000a00a421580970172022439d86a70ac6102420683e307aa475c363800d007a02940438249070a4e140d2819b03563a8c01f85010e4e01b492580b081731784128820123ea181a04bc029085600142f08097016f1cdc60d8606812f181c00280250aee0f3404b40af8bc2013c206833c814b4174008803c812f00a421585e1012e001404f81ec812f181c82e92cb081a00948eb8005001a00f412c824900210246150835706a60c5a032c2110392077c7c64029804a00a42f08965262e181c00292cb01121ccc9b1816b07ce01941068091012e0e3412a91930c520ccc2fe80a1811a481204bc025000a00a430392cb0112024484c85e112ca4c5c0328081041a1ccc9b1816b081a0f9c7c19407001a0964311800702320284052808d04ee025a052cb3702c22adc01e40a18f6e0b2c0468097a32600ca048c025005217840328081041a181c00292cb011210347c19407250e188c04b877b170a0f345a483ad1e41019601280290bc2259498b8607000a4b2c044873302d610341f38091014206541c68087049a4fa401890b300ca0a9c0c4826506650286002809f27d2021a048c025000a00a430392cb0112024484c800d0bc23e0c206803d071e0f440168007273e011a048c00d000a178401280291f064b2c206803d071e0f444b28607011205ac18780e704b209249cf8010811317841ef8c1a80c714b40a9402d866204640034029800a009400685e1244a4b2c4b28607081a10242b18575183642bc031820d010214cc01c80290112095431485fd0b3a17fc0e782a7079a00b491a408982ea019e6f580231f4100a6430888700520cc40034063804a001430392cb0812489400683d10a5a41745ea8c0317fe30043b08fe4808f046460a81cd169a09640f78010807b37940118f9c805321844438118800f372c0118f7a800b0094002800718a2109c2c886490da217844a693170ad65034014821f0e6e08142e792190d1248ec5bb86708053109c2f08591129a192498b856b01d2503496482d911de1de4417810d042608142408d9a800f001499c8024800b001c9fd8005005208ac0038025007a1c3c0c5871b084e3acc84087030e2a00240288499005e057ca06867108fe490426884c908c21404023911f0c9a30744f189f51f25011e2f084270052001c017815f000a00f43818715004a5034338847f093208ac0049241099202dc2808b230e1e062c0728173175a0ab40cd805f05ad00f60028409259500de0d2831e8053109c003802f02be00940028eb3081250342f0807915e201c410693ed0102471c965802902fe0634a038259030e15d43818f7f2592) (ReplayFast.packedGroup 6 0x30749764037805a001487d803f008e00dc12b83ed00fa306201bc081006d011e016803f07da010c38a871b0e06001487d8081006e095c60c83d71f16158c0028047180a06c40d2863500963ff47518df502463b8201bc3ed000a00dc1eb80479826305c0d8875717fd00fe01680430812001487d8081012200fc30485e3008e01248158c1900c70f5c42f4049812e3062023c081000a012201ec081012e07441eb9371007900fe002809101021c6c87d807500c63e2c01f825900d627d42678b932012011a01fc00501220f5c01f8c18809300dc02440758e361c0c8408845026e127c1528ea280c700140408037012243ec024c3d717b6304c3ac8c16808f060c08781268087001401690fb008e229c0218f830da647041c2808100da0104002802d21f6011c45380430a5a15dc7c186d30bc647041c2808100da318422991cb256e1b9405f8063040240ac04e809f0092385431b811d202d01268e0939d017e1a4c37280490fb601d46a180171bd501d603a8bd501962c1a024c32f25da046c024925b0779027e6308385064a0c8c97681d5001e027c08981b305da0a8c15291a701e9027e100835b14a20bb41de936d19563c2a04ed019023a4052031c005012e4032023c04700c502561e4825700fb4e544254063800a020402083c9013a018c9ad880f012a005c03e8e0a813b18dc0314041808237da04acd5b083a358a031ce1700463f42023c005005a43ec04a80470a5a472c1f6837b07160e14002887704ae066c0d281d723da430c87a81d10cc206642c28062808f00b404a83ed070a44b400290fb21c21b5402381b10336069408a80cf15a6012e0b6876d0eb62c82023c3ed225a43ec2968b930102095401b80470095025e12c930110950256016800521f6024403640479aaa00740234091a1524e248664075a6da01d41918117022a000c0b7815f055901d6976832f02be436a036cbd50a5a0b32023c5130a223ef201bc6410c72383c0118fca805b4ce401680370296487201cc5770c0d00de01c802d08123aac01b4041802e351a01cc02d0812010400280810c0e15f430585770aea01b41e880391f261afc03a8047079101d62f2857705ce0d6c85682a5123e06da01cc03906d501b601684090c16181c2bb80050afa3aac4b28081008200e41b58f9307ae01b412c8013079101b649f806b076a4c5408c91c9026e42b201fc253002500b6016803f034a487201fc005005a00fc30385770aea4dbc443806384ae02041e88b4f007900b603d803f0082181c2bb808107a200e4002936f007a2d3c035806323a600b408c80bf1f1500f601e80bf183100fe03d808112ca181c2bb803f07ae30e201fc6070aee2594002803f21f20e2c1bd917f07ae0ee4034c3b726e208ba01fc041000a00fc35286a706d631a465a8cad197e3e4c6618cc5025e18dc18a802308a6229c6544065820a41ec02981f480872354453403f8c0e15d42b1857712ca010400290f90102010c88d806b007e01941b591d302322f5c296817480cb3aac7c9811906220d6c1ca91ad02160114011837c808b39247e38fc302063b62021c0810c0e15d42b18577000a0964148930100860a54360836b01ee0f22021c0050c0e158c12c93010522020487c85750aee3aac020806506d63e4c02183ab0ac615dc05e809d156e0f22021c39501461fc41274041808a181c002936f27fe15d42bb8ec5070a02041e880430e8e01a488d804080d31d1c1c2806906d62d3c1e44069870a0964032d1550d8101169ff86070aee25940228c3902be00bc1eb4045808a17943038575241e0fe42b1857712ca001476283850102010c01f80c304b209d4980824f22fe0ef422687f0808b182c1f386070aea158c2bb8965000a3b141c2808100861d1c01f82590d7e0f5c980836b169e4032021c3850c0e0a54360804304b2227c073804080870a541518385213601061b58394807f0724105902b1e16099c6cd403b80aa0b22009c5a3002500e682e80748063098c0ec40298d5601b2013c4a1248100961fa840a801b3a9c0bd400787820a1a002c03b004a001c006800526b20c62008d21920a2084c0eb4007801a00146288029000e1bf438880250bc24894008804f008601ec03c83d11e3e00c402283ed004d00c60128005002200346288029000e1c3c388807b0bc2010c90e804f0dfa1d2c37281c9013e082c100825322a2050c4228629058e3c2c9b183eb1ece099c0ad91ef1fb63f4c229811d0211009e0068005002201e4012922518a200a4003870f0e220c2c03d85e100863c7c1e8921d009e1bf412c8045180a092c12487810eea01049b1884518362d241f5824700621edc05682cb011a114495780d100650046012800d000a489418c4007801a00146288029004a009c1f68007081a487419581a5244a01e48e3825707a202441c88f1f052e0042003c025244a314401480070812009c1f68039238e00340028c51005200941e68065007900e60038409238e00340028c510052001c381802705a2178460d83ef004a1c6c1f6803900d2020401f406998a20f4401e8045980a00445a79363052e06d40508044800f009c6288029004a001c21680510bc201cc1268825043218ac12b92c900d2075a044c00b03a501a62f085630aea180c19e4007800e10ac013800518a200a401285e1104a)) (q (ReplayFast.packedGroup 6 0x1014053937e80574fc400484ad0056022c004803b1a96104c02f80778c6e01da02fc01f19f900ee256803b00574fe4015805f0042338202fcc0f00bd00ee01d8d0b0116104c6a68637086e47f4407408b8a1a352a01dc145070a18440458f87120e1d24674803b181e315c111805f804234aa01dc03b0c6e104c02f8e131a9601de9d2843680bf1c440bb8338807731541118342801300246698037803e33da004c42f010e002466980af181e338a004c0371a9e12b49fc800923ae334c01d92f100ae1e6c40892c51a9900269fc8405082612b4669803b001202d402f846b08c602b41ce8d4d0c6e4b1472f881101a601dc1c7852322d24832069c00b03aa4bc202fc4250322069c0d090e715ca017c0fe40b584fa114c45380211a5233840818d0280134fe405a842501a6490c1d3802d000600240af80a681a74fe405a8425095a00ec2098463073a353431b92c511ce204406992b700ee148c8a64077884a1014256829f238229ec30680770bb24a2462740b5895a00ec209827d08a6229c06d86370169036e6758d5d0206343205ad2f11cbd00de6a78131011622cc9fc802d08a6334c6a68d2f1a9618dc0978314805b0e9c9f28037016900660518019005a01bc05180db00310376256904900ed036e01680d980e64f5a032c2e70dbe019203bc405053e2b9403b91a681a7101457280a7220102ce1d38b63006e509c05940a185320a5c8fb402d805a028405b40cba5da057a05bc07b1c4902860168407009e02dc30880cb0c6602841df90351b1a15b42ae845301a601ec0a7850702360c542f684ad0afe11c479585eb088e23f2069c0cb00f60efc6c68453206a1524203845d095a036c06c85070236034a06cc3bf206a15746c685ed080e184406c92592821036e31985db095a0eb49ae8811225e141c2fb811b0de20c547c740d9880e04e402c40d38c6612b475f84951e0a3be484b823709810286050802c819701ec05093f91e5d028603d80a11e5903167b480df1e1100b606280cb002e35d4319802d03264aa2016c7a50059034623192428197031405b8017019635d41df8dff23ae373406f8dbe818b031400b8d75019f18cc1bc40c5818a005c065cdfd014235d2062c0b718a212b401593f91bfe39541e28f6a8187203c3d1802c8177303c72540b7802e026405f807b1bc1006600c8073002e01bc6d44019814602dc062801901b900ae22e83e50a9e15c410783bf0056248c1ef93cd087a45f42bf83b70d364602022c0cb0089006600b80b70032030405d93dc808b109c1df8c39008902ee06180ba819b37ec8ef8d98818718f42ee84dd1bf500662178005016e37fc05f80c3016e314400c8dfd1bc2032e21583bf0df6164461c848308fe065c312894d0e7608248cc85d0817702fc6fe80bb1bc1004e0b884a51206453c17b8093234a004a00ccc51003636fca11823d082a18f421a880f0f4601740b182c1085e001400c40c9854a0bb2009c4a500262ac44814019882a067c6e6838518ce12b406480191b0d031605180b7018903260a28ec504f24e7436b871d0cba196c23591a912c1031600b8d74808b0efc10b8044818702dc9f840c1885e00146ff40bb877e16442b8820f0ba102de03d80b7017502f64538577240d02de05b8e2500321054737814f07864aa205bc0b701773cc405cc42f000a3cba05bcebf016e105471240b798a207a40cf809904661bc409f85ed095a10bc05b83ad0a5e3cc47968c7d172a085c39140b7880e50447988f2d18fa065a051c0a3016301ec78840af8bb618cc82240a381463752052d26f0f31028e00b8d368143473494a92c4813f053424c91350a3e10ac8a68eba813b02fc6f14075882201d204bc0bf1ec1025620a84111aed02463918f870e39023e05f8e4a80fb0a848e84043880a485c1e08895123200bc2b98471088a010c1f783b680eb105472b406d8bba1372035c6a90775019e1f7853b2285018e266879913cd012e2868f38809302fc6f04047a49e247a022c1970565010e0178449088a16d400a401382de0b7c009404198a2466c20285770506483201ecf99073a429a01bc57714c900b6121932a802301ec0084013826a0452008c02d000a004c2b5820f27fa290c00893e1006e43d40a381ab273100de2b5871b0812083c95b93fd04b24e1c60e8147273211849c64011802615ac1078a43005a1af40028037080a229c22e886b241a118c0089419262500de0168013041e15ac95b93fd000a00f412c8037270e01048f08c1d1f264e0c047810b0086381c6bd8e0b06b2367a021c0230089010601680130ad64ff401e8037041e47b452186bd256e020438292ff0082019c00885cf20d2163c1d78ead0ce1010605f82b91bed00f610786bd070a43d452a81ab034a11b48f14037802615ac002802d21f600440364013805a00140218715008e00dc009825f012a102430485e323961c5412f8047000a02041e4803d2056018a009c02d0086011c01b87150e361c0c002804107da02041e483d704ae0e2c2b1840900262d3c60293850b0a06947fe9363240a118426a4041805a010c03a871b008e00dc7c9800521f6020404880410792012403589f5099e06441eb8f9304c204b431b82311c2d01260408047000a09641eb8012808f1c6c2bb88a708be455c04091cb27c2465c01fc29b02be) (q (ReplayFast.packedGroup 6 0x560108efe800f00041e0802f084a0edc23f9143001a002463d803d1e5e001c5c7840500862e341b48eed053e3afc49f8125009a02a4468400f800201e46d4800d81020002004c0091e7600240008079001e36ac6078e26801300040048015003608547a3863d0019006e00d801d80423c0200dc00100f236ca00ac00f0012005400e801b0a1a303c714401b8002085411a801a803b0004004807927564d74407841d1b59005600780150012003c00e85ed0002009400d850d044e38a2012c079043900763198001005e0f0410d8079009a36b49d58d6d1b4200649b085491022203c5b5912f0f4605a48ea932b258236d200dc001005e0f045b585491dda0f7c1f380692285006601783c1235d00267988009001e00566078e24802700041e0802f084a0edc241914318f6083491a80110a7615c49b8859b039e0a5c07980ab04760f9c44a4011878200bc21283b708fe00f41d280d503ae02ac2bf4009800200246d4400f80e20002006c06d1e8100261e0802f084a0edc23f9143206a363434b893f08e20134054850680074e949b040018002000c68a400180f6000c000802319a5000e00e80018006000469b4003800200c400180010055000e000800918a235240088003001e01cc126912719a6003400f8cf0801b466c753803500a2109c201846722ae00342b28ffd02aa45bc240844d01a206240198128801f334c02d802103f5000e6a4800f19a633a4022801f085e001467b80271a9e10540018d4c801f33a46a48cd3006e01142178005014e004c00791e71a9d003e49691251022203c00a8c571a1e357c00784cd1f2100568928024802724b48928d5d1aca3154686800f00c634ca008c00100220ad468a401198a200040048d49002635446698011003e33fc12193f919fa18dc96740138002334c6078d508023004400a80190036346c911801319bd006e23384251a3633a40288ea715c90056008914b0032333468c863d0036455c2a4914b19d2005408d8235109e397c2088d608037034424c84250bda455c2a4914b08ce006c0288ea725d217649db8235008217e42859176803733b411a884e80330ad4008cd150022452c8928147125a006c0168019070a1c6c01d8eda8033488c4969125082a006428584330042203c68e8d03099a34a2016cd6b1a1e357c9e381670486018200dc92d028e455c2338c4d19b601ac2b98561005a3ff44b59226802310548a5801b19a60044013c13d008d009620a80ac803710548a5912519a600460e18003a3ce02b4408400180020ac40008011001202c4001807b0171000e203803f00364ddc628800300f6035a001c07b1df2101c02c919b082a01ec0228427009e3afc796863d086a203c3d1805d0092058ca048499229e2b84262847f004e1424001862107790046000806f00020ac4000800901623144008803f016e01ec203805900a63cc403d814102364cbc01280391e5d009675f8f2f004a006c5c18efc804b101c0278425093207d41398025018a142c31b80c30871014e03d811e8093477c795403f80f63ca2008c07b1e62033c7124001802e0002007cb570e0e3b12000c0090022375401f80491b5231446fc842f000a37fc0008095008a109c2018dfd0c7a10d440787a327ba017c029849f25d217a42f3800f260e058c02e8d74801f000c007809302be4bea02fc0cd1ae900062138403093224b428f914d00be053489a89310e32117c8ba809f22d600040058595135a151c50a83b880bf030402f841505f5017e0228dfd0c7a10d4408912f27ba017c70185fb1b99017e8cd84990a3e109c8a680450a7e0e3c07d87370dfe407423f92e5234a4e7c0448ae08023004400b8dd4802303640084015885200d4233915720d600541de905f224d0056233906b13f2017c1de40139d4e10a401a805108ce455c9e885730ac208940468015002602ca035c4030e36053417a405fa2ae01f4844404188064c6410384d2807f01cc6d440118012004401f808f017e010402f8fe3017e10bc03582291fc101ae05f83c51ec1017e05f842f1bce08a400d8dba808302fc02f80bf019e37a201fc017013900460048011002e35d401f8d751bf201ac6d48499084a147c8a680411bfd01ae7008da91b7e37fc51c80df1b99017e6078fe2802300246288011002e35d401fc03f0c66380201fc3791c0100f6355806a8073488c2bb80410072472c01f403b880a44f423391571856429c01e826b0191004600880171bfd0066233814722ae41e401688570ae615847fe800302bd004600b8df9085e021c9ee842f01360042004c019001200c605f8d408013028c00c800900e63452009d3f9080a10a401a8ea7017a0282004c02b085e021c62880090062017c6288009007600c46698d5119d2109c20a8d4f0116004c6838495014a03fa056c1011a0d004e00980a780423492045cd4f00da352a01dc0310076017e6a880451a9e18f46a6403b806234bc66983771a9d00c621780051aa10026004802b80f63452004cc5119a610bc043800927f2017a004c02b0012017c01d8037080a0344018851318a6354c97c88630ae6483a018c4250062104c053808a806300c413c85770195029e21286390c6e31546b4938b01b9022e21b80211022041c681403b884a014c252890302e2453c049803b00bf353c6078ce88077) (ReplayFast.packedGroup 5 0xe00140018085002e0002003c081000b000c0028083002e3452000c0011a89000e001800700fe36a2003c08500070004790807b000500160008f20800737b4000c00f004600347888003001a02e400c8015001e000421793fb0006001400384ad0016083400983c1005e4bac2139147007a0204a129143002215242bc8c45046a002413d84ad00aa3d2486e851307b62e546e180911dcd00262ca842f070e0024943400b801e0064000800300264bac1a140078032005400093fb00060034003820d00364baca12800b1e6d0026311878f001207aa00dc007001e02fc00c801500363f9c9e6801f1d35006e00080bf00322c4c7ef4007801a0064000842f0006001400992eb000d0066000807101023894000801b078200bc31e800f27f6105400e820d246a008425680110a92177411a85f9109a214c42887a1102e015c21b84af24dd004600880188043000400193fb002a006c1e0802f0102007491a8f29001700bc1e09147018e109c8a18595007a100c928919b112a03cc772800b26f100760078001010209c200dc01b000201c4047401b802a006c000820d001a003c05f84150c7a479c408912f0bba08d42fc8e5f0a92287c8f694011cd5006e0078021012d005600a800100260204000800325d63cb200ac63d002a003c1bb8bf6800f001c79b40158002004c01783c10006020400a923527f63ca401783c1228e031c21391430b2a00f4201925107ee41948cd889501e600a4772907f052a44842f4873b00ca141426486e2802b003c000800325d610bc0028007004d00268a2847f0a5d000e001800d1e61000e05f80090006004e169800080073144000800308060f040178895007a4a6422f940b0e06182a004c0091fc2002400080791bc2000403880ba801300040018403078200bc9288895123201e40408015000e083491a8013001248540e7401580022c4c00a8eff004236c200ac001162601c400a8021181e388200ac6330bb6000420189190a9201c46b683a100022c4c0124013a6e24a142da400980120fbc212907f0b6a4de411f4009805e0edc9b893790fa9001e2018919282a019c9864003801a0264000800d0012000c0038f3923b2009a003c01b0007000400680090026000c7a591d90039000e0098001000e003400a921723b200ac00091d90006008477e401580260004038800700ea00340048f3f0096005403b8f44802b000410a8014805718dc1a14013800201e47008007000201e400693ab00e201d40048db11b5a485c03b8dae800f0034003801b0026009e0108efa80270034009401b83820002003c007001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32979 : (runProg 6 (evenMask 217) (s32979,get4 s32979 0) p32979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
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
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h16 h21 h24 h36 h38 h44 h72 h85 h86 h88 h108 h120
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32979 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R Z7820 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u88 Z1016 88),(R Z4564 u36 36),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1934 101),(R Z5771 u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2784,(R (R Z7020 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3881,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1354,(R Z4720 u120 120),Z1354,Z1354⟩,⟨Z2211,Z6358,Z2211,Z2211⟩,⟨(R u57 Z2953 57),(R (R Z7208 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z628,Z4206,Z628,Z628⟩,⟨Z1509,Z5165,Z1509,Z1509⟩,⟨Z2430,Z6762,Z2430,Z2430⟩,⟨Z3188,(R Z7409 u16 16),Z3188,Z3188⟩⟩,⟨⟨Z768,Z4370,Z768,Z768⟩,⟨Z1644,(R (R Z5466 u36 36) u86 86),Z1644,Z1644⟩,⟨Z2591,Z6906,Z2591,Z2591⟩,⟨Z3302,Z7693,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3716,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u21 Z1044 21),Z4604,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1974 37),(R Z5798 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2843,(R Z7068 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z488,(R Z4084 u36 36),Z488,Z488⟩,⟨(R u91 Z1387 91),Z5037,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z6556,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7267,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z678,Z4252,Z678,Z678⟩,⟨Z1532,Z5191,Z1532,Z1532⟩,⟨Z2469,Z6797,Z2469,Z2469⟩,⟨Z3207,(R (R (R Z7461 u16 16) u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u72 Z814 72),(R Z4432 u36 36),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R Z1760 u66 66),(R Z5532 u36 36),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2646,(R Z6932 u16 16),Z2646,Z2646⟩,⟨Z3380,Z7740,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z175,Z3775,Z175,Z175⟩,⟨(R u21 Z1162 21),Z4648,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2058 u120 120),(R Z5857 u120 120),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2876,(R (R Z7130 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u91 Z541 91),(R Z4132 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),(R Z5090 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),Z6696,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3100,(R Z7301 u16 16),Z3100,Z3100⟩⟩,⟨⟨Z706,Z4292,Z706,Z706⟩,⟨(R u27 Z1559 27),(R Z5342 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),(R (R Z6849 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3258,(R Z7481 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z896,Z4484,Z896,Z896⟩,⟨Z1848,(R Z5634 u120 120),Z1848,Z1848⟩,⟨Z2682,Z6953,Z2682,Z2682⟩,⟨Z3509,Z7756,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3833,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4682,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2150,(R (R Z6073 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u121 Z2935 121),Z7182,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z592,Z4168,Z592,Z592⟩,⟨Z1483,Z5136,Z1483,Z1483⟩,⟨Z2383,Z6734,Z2383,Z2383⟩,⟨(R u121 Z3150 121),Z7375,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z723,(R Z4334 u86 86),Z723,Z723⟩,⟨(R u91 Z1597 91),Z5405,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z6876,Z2573,Z2573⟩,⟨Z3275,(R (R Z7532 u44 44) u108 108),Z3275,Z3275⟩⟩,⟨⟨(R u91 Z964 91),Z4524,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),(R Z5734 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2729 101),(R (R Z7002 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3579,(R (R Z7779 u44 44) u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R (R Z7826 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u88 Z1022 88),(R (R Z4574 u36 36) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1939 101),(R (R Z5775 u36 36) u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2802 u86 86) u120 120),Z7028,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1363 27),Z4728,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2220 u108 108),(R (R Z6374 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2973 121),Z7242,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,(R Z4216 u36 36),Z647,Z647⟩,⟨Z1513,Z5175,Z1513,Z1513⟩,⟨Z2434,Z6773,Z2434,Z2434⟩,⟨Z3195,(R Z7440 u16 16),Z3195,Z3195⟩⟩,⟨⟨Z773,Z4396,Z773,Z773⟩,⟨Z1648,(R Z5474 u86 86),Z1648,Z1648⟩,⟨Z2600,Z6911,Z2600,Z2600⟩,⟨(R Z3311 u120 120),(R (R Z7698 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3742,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4614,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1997 101),(R Z5819 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2855 u120 120),(R Z7077 u16 16),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z498,Z4100,Z498,Z498⟩,⟨(R u91 Z1391 91),Z5072,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z6568,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7275 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z688,Z4262,Z688,Z688⟩,⟨Z1539,(R Z5221 u86 86),Z1539,Z1539⟩,⟨Z2477,Z6801,Z2477,Z2477⟩,⟨Z3211,(R (R (R Z7468 u16 16) u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z819,Z4448,Z819,Z819⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨Z2651,(R (R (R Z6939 u16 16) u44 44) u108 108),Z2651,Z2651⟩,⟨Z3388,Z7744,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3784,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u88 Z1181 88),(R Z4658 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u121 Z2100 121),(R Z5871 u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),Z7136,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4142,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),(R Z5095 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,Z6714,Z2367,Z2367⟩,⟨Z3105,(R (R Z7313 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z711,Z4308,Z711,Z711⟩,⟨(R u27 Z1566 27),(R Z5375 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,(R (R Z6863 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3263,(R Z7485 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z913,Z4492,Z913,Z913⟩,⟨Z1860,Z5661,Z1860,Z1860⟩,⟨Z2689,Z6982,Z2689,Z2689⟩,⟨Z3517,Z7763,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z352,Z3860,Z352,Z352⟩,⟨Z1324,Z4690,Z1324,Z1324⟩,⟨Z2162,Z6100,Z2162,Z2162⟩,⟨(R u121 Z2940 121),(R Z7192 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z603,(R Z4176 u120 120),Z603,Z603⟩,⟨Z1496,(R Z5144 u120 120),Z1496,Z1496⟩,⟨Z2392,(R (R Z6741 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3166,(R (R Z7380 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z740,(R Z4344 u86 86),Z740,Z740⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5431 u86 86),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2579,Z6880,Z2579,Z2579⟩,⟨Z3279,(R (R Z7548 u44 44) u108 108),Z3279,Z3279⟩⟩,⟨⟨(R u91 Z973 91),Z4532,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),(R Z5747 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),Z7007,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3613,Z7786,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R (R Z7831 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1029,(R Z4582 u36 36),Z1029,Z1029⟩,⟨(R u37 Z1960 37),(R Z5780 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z7033,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1377 27),Z4914,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),(R (R Z6508 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z665,Z4228,Z665,Z665⟩,⟨Z1517,Z5180,Z1517,Z1517⟩,⟨Z2443,(R Z6783 u16 16),Z2443,Z2443⟩,⟨Z3199,(R (R (R Z7446 u16 16) u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u72 Z805 72),(R Z4408 u120 120),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1655,(R (R Z5490 u86 86) u120 120),Z1655,Z1655⟩,⟨Z2626,(R Z6917 u16 16),Z2626,Z2626⟩,⟨(R Z3316 u120 120),(R (R Z7715 u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3749,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1103 21),Z4626,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5847 u120 120),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2861,Z7087,Z2861,Z2861⟩⟩,⟨⟨(R Z507 u66 66),Z4112,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1395 27),Z5079,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2339,(R (R Z6641 u44 44) u108 108),Z2339,Z2339⟩,⟨(R Z3073 u44 44),Z7280,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z698,Z4270,Z698,Z698⟩,⟨(R Z1548 u86 86),Z5261,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2484 u108 108),Z6833,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3236,(R (R (R Z7472 u16 16) u44 44) u108 108),Z3236,Z3236⟩⟩,⟨⟨(R u72 Z823 72),Z4460,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1801,Z5601,Z1801,Z1801⟩,⟨Z2658,(R Z6943 u16 16),Z2658,Z2658⟩,⟨Z3434,(R (R Z7748 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3816,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1232 88),Z4666,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2112,(R (R Z6002 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u57 Z2925 57),Z7146,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4150 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z5115,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,Z6723,Z2374,Z2374⟩,⟨(R u121 Z3132 121),Z7347,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z715,(R Z4318 u86 86),Z715,Z715⟩,⟨(R u91 Z1580 91),(R Z5379 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R (R Z6867 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3267,Z7516,Z3267,Z3267⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4502,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1867,(R Z5689 u120 120),Z1867,Z1867⟩,⟨(R Z2696 u120 120),Z6988,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3563,Z7768,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z3864,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1330,Z4700,Z1330,Z1330⟩,⟨(R Z2166 u108 108),Z6196,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7196 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4184,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1501,(R Z5151 u36 36),Z1501,Z1501⟩,⟨Z2406,(R Z6749 u16 16),Z2406,Z2406⟩,⟨Z3178,Z7394,Z3178,Z3178⟩⟩,⟨⟨Z754,(R (R Z4354 u86 86) u120 120),Z754,Z754⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5441 u86 86),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2583,Z6891,Z2583,Z2583⟩,⟨Z3283,Z7554,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z982 91),Z4542,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z5751,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2766,Z7011,Z2766,Z2766⟩,⟨Z3618,Z7793,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3696,Z7848,(R u2 (R u1 Z37 1) 2)⟩,⟨(R u88 Z1033 88),Z4592,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1970 37),(R Z5787 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,(R Z7038 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,⟨(R u91 Z1381 91),Z4988,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),(R (R Z6544 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2981 121),Z7256,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z670,Z4242,Z670,Z670⟩,⟨Z1521,(R Z5187 u120 120),Z1521,Z1521⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z6789 u16 16),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3203,(R Z7450 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z810,Z4420,Z810,Z810⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5503 u86 86) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2641,(R (R Z6925 u44 44) u108 108),Z2641,Z2641⟩,⟨Z3372,Z7727,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z4638,Z1114,Z1114⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5851,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2867,Z7118,Z2867,Z2867⟩⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,⟨(R u27 Z1399 27),(R Z5084 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z6677,Z2348,Z2348⟩,⟨(R Z3077 u44 44),(R Z7296 u16 16),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z702,Z4280,Z702,Z702⟩,⟨(R Z1552 u86 86),Z5293,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u57 Z2490 57),Z6842,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,(R Z7476 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z872 65),Z4472,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1814,(R Z5612 u36 36),Z1814,Z1814⟩,⟨Z2675,Z6949,Z2675,Z2675⟩,⟨Z3443,(R (R Z7752 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z3826,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),Z4674,(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R Z2140 u44 44),(R Z6044 u16 16),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2931 121),(R Z7173 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4160,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨Z2379,Z6727,Z2379,Z2379⟩,⟨(R u121 Z3142 121),Z7361,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z719,(R Z4326 u86 86),Z719,Z719⟩,⟨(R u91 Z1590 91),(R Z5399 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2567,Z6872,Z2567,Z2567⟩,⟨Z3271,(R (R Z7524 u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z936,Z4512,Z936,Z936⟩,⟨(R u37 Z1879 37),(R Z5710 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,Z6996,Z2700,Z2700⟩,⟨Z3569,Z7775,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z391 72) 88),Z3875,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1350,(R Z4712 u120 120),Z1350,Z1350⟩,⟨Z2170,(R Z6308 u16 16),Z2170,Z2170⟩,⟨(R u57 Z2949 57),Z7204,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4192,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1505,(R Z5156 u36 36),Z1505,Z1505⟩,⟨Z2420,Z6758,Z2420,Z2420⟩,⟨Z3182,(R (R (R Z7404 u16 16) u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z763,(R Z4362 u86 86),Z763,Z763⟩,⟨Z1636,(R Z5452 u86 86),Z1636,Z1636⟩,⟨Z2587,Z6897,Z2587,Z2587⟩,⟨Z3294,Z7565,Z3294,Z3294⟩⟩,⟨⟨(R Z1010 u24 24),Z4550,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1903 101),(R Z5760 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2776 u38 38),(R (R Z7016 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3635,(R (R Z7802 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7822 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1018,(R Z4568 u36 36),Z1018,Z1018⟩,⟨(R u101 Z1936 101),(R Z5772 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2796,(R (R Z7021 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3883,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1355,Z4722,Z1355,Z1355⟩,⟨Z2214,Z6360,Z2214,Z2214⟩,⟨(R u57 Z2954 57),Z7212,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4210,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1510,Z5171,Z1510,Z1510⟩,⟨Z2431,Z6765,Z2431,Z2431⟩,⟨Z3192,(R Z7434 u16 16),Z3192,Z3192⟩⟩,⟨⟨Z770,Z4378,Z770,Z770⟩,⟨Z1645,(R (R Z5467 u36 36) u86 86),Z1645,Z1645⟩,⟨Z2592,Z6907,Z2592,Z2592⟩,⟨Z3303,Z7694,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3719,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u21 Z1051 21),(R Z4608 u120 120),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1985 101),Z5799,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2850,(R Z7074 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z491,Z4088,Z491,Z491⟩,⟨(R u91 Z1388 91),(R Z5038 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),Z6558,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7271,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z679,(R Z4254 u86 86),Z679,Z679⟩,⟨Z1533,Z5192,Z1533,Z1533⟩,⟨Z2471,Z6798,Z2471,Z2471⟩,⟨Z3208,(R Z7462 u16 16),Z3208,Z3208⟩⟩,⟨⟨Z815,Z4436,Z815,Z815⟩,⟨(R Z1761 u66 66),(R Z5544 u36 36),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2647,(R Z6935 u16 16),Z2647,Z2647⟩,⟨Z3382,(R (R Z7741 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z176,Z3776,Z176,Z176⟩,⟨(R u21 Z1164 21),Z4650,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2067 57),(R Z5863 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2881 u24 24),Z7131,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u91 Z544 91),Z4134,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1404 27),(R Z5091 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,Z6700,Z2361,Z2361⟩,⟨(R Z3101 u108 108),(R Z7303 u16 16),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z707,Z4296,Z707,Z707⟩,⟨(R u27 Z1560 27),Z5345,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),Z6855,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3259,(R Z7482 u16 16),Z3259,Z3259⟩⟩,⟨⟨Z898,Z4486,Z898,Z898⟩,⟨Z1854,Z5636,Z1854,Z1854⟩,⟨Z2683,Z6955,Z2683,Z2683⟩,⟨Z3510,Z7758,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3854,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4684,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2152,(R (R Z6074 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u121 Z2936 121),Z7187,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z593,Z4170,Z593,Z593⟩,⟨Z1489,(R Z5138 u36 36),Z1489,Z1489⟩,⟨Z2386,Z6737,Z2386,Z2386⟩,⟨Z3155,Z7376,Z3155,Z3155⟩⟩,⟨⟨Z724,(R Z4336 u86 86),Z724,Z724⟩,⟨(R u91 Z1598 91),(R Z5408 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,Z6877,Z2574,Z2574⟩,⟨Z3276,Z7541,Z3276,Z3276⟩⟩,⟨⟨(R u91 Z967 91),Z4526,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),Z5735,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2732 101),Z7003,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3589,(R (R Z7780 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3666,(R (R Z7827 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u88 Z1026 88),(R (R Z4576 u36 36) u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1940 101),(R Z5776 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2803 u86 86) u120 120),Z7030,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4050,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1365 27),Z4730,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2221 u108 108),Z6380,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2974 121),Z7244,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z650,Z4220,Z650,Z650⟩,⟨Z1514,Z5176,Z1514,Z1514⟩,⟨Z2435,Z6774,Z2435,Z2435⟩,⟨Z3196,(R Z7441 u16 16),Z3196,Z3196⟩⟩,⟨⟨Z774,Z4398,Z774,Z774⟩,⟨(R u88 Z1649 88),(R Z5479 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2616,Z6913,Z2616,Z2616⟩,⟨(R Z3312 u120 120),(R (R Z7705 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3743,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1100 21),Z4616,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1998 101),Z5841,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2856 u120 120),(R Z7079 u16 16),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,⟨(R u91 Z1392 91),Z5076,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,Z6600,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7277 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z689,Z4264,Z689,Z689⟩,⟨Z1542,Z5240,Z1542,Z1542⟩,⟨Z2481,Z6803,Z2481,Z2481⟩,⟨Z3219,(R (R (R Z7469 u16 16) u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u72 Z820 72),Z4452,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),(R Z5594 u120 120),(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,⟨Z2652,(R Z6940 u16 16),Z2652,Z2652⟩,⟨Z3390,Z7745,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z187,Z3787,Z187,Z187⟩,⟨(R u88 Z1183 88),(R Z4660 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u121 Z2102 121),Z5872,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2918 57),(R (R Z7138 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4144,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),(R (R Z5098 u86 86) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,Z6715,Z2368,Z2368⟩,⟨(R u57 Z3106 57),Z7314,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z712,Z4312,Z712,Z712⟩,⟨(R u27 Z1570 27),(R Z5376 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2553,(R (R Z6864 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3264,(R Z7486 u16 16),Z3264,Z3264⟩⟩,⟨⟨Z918,Z4496,Z918,Z918⟩,⟨Z1863,(R Z5667 u36 36),Z1863,Z1863⟩,⟨Z2693,Z6983,Z2693,Z2693⟩,⟨Z3519,Z7764,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u72 Z380 72),Z3861,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1327,Z4692,Z1327,Z1327⟩,⟨Z2163,Z6140,Z2163,Z2163⟩,⟨(R u121 Z2941 121),(R Z7193 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z605,Z4178,Z605,Z605⟩,⟨(R Z1498 u85 85),Z5145,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2395,Z6744,Z2395,Z2395⟩,⟨Z3172,(R (R Z7382 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R Z747 u16 16),(R Z4346 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1628 u24 24),(R Z5432 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2580,Z6881,Z2580,Z2580⟩,⟨Z3280,(R (R Z7549 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z977 91),Z4536,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),(R Z5748 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2748 u85 85),Z7008,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3614,Z7787,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3691,Z7839,(R u65 Z33 65)⟩,⟨Z1030,(R Z4584 u36 36),Z1030,Z1030⟩,⟨(R u37 Z1961 37),(R (R Z5783 u36 36) u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2808,Z7034,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),(R Z4917 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2281 37),Z6536,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),Z7251,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z666,Z4230,Z666,Z666⟩,⟨Z1518,Z5181,Z1518,Z1518⟩,⟨Z2449,(R Z6785 u16 16),Z2449,Z2449⟩,⟨Z3200,(R Z7447 u16 16),Z3200,Z3200⟩⟩,⟨⟨Z806,Z4412,Z806,Z806⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5491 u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2630,Z6921,Z2630,Z2630⟩,⟨Z3337,(R (R Z7717 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3750,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1104 21),Z4628,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5848 u120 120),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2862,(R (R Z7088 u44 44) u108 108),Z2862,Z2862⟩⟩,⟨⟨(R Z509 u66 66),Z4114,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1396 27),Z5081,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,(R (R Z6642 u44 44) u108 108),Z2341,Z2341⟩,⟨Z3074,Z7282,Z3074,Z3074⟩⟩,⟨⟨Z699,Z4272,Z699,Z699⟩,⟨Z1549,(R Z5270 u36 36),Z1549,Z1549⟩,⟨Z2485,Z6835,Z2485,Z2485⟩,⟨Z3239,(R (R (R Z7473 u16 16) u44 44) u108 108),Z3239,Z3239⟩⟩,⟨⟨Z826,Z4464,Z826,Z826⟩,⟨Z1811,(R Z5604 u120 120),Z1811,Z1811⟩,⟨Z2660,(R Z6944 u16 16),Z2660,Z2660⟩,⟨Z3436,(R (R Z7749 u44 44) u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3817,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4668,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2117,(R (R Z6004 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2926 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z560,(R Z4152 u36 36),Z560,Z560⟩,⟨(R u91 Z1429 91),Z5116,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,(R (R Z6724 u44 44) u108 108),Z2376,Z2376⟩,⟨(R u121 Z3136 121),(R (R Z7355 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z716,(R Z4320 u86 86),Z716,Z716⟩,⟨(R u91 Z1584 91),(R Z5381 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2562,(R (R Z6868 u44 44) u108 108),Z2562,Z2562⟩,⟨Z3268,Z7519,Z3268,Z3268⟩⟩,⟨⟨(R Z933 u66 66),Z4504,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1868 u108 108),Z5691,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2697,Z6993,Z2697,Z2697⟩,⟨Z3564,(R (R Z7769 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z387 72) 88),Z3866,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1331,Z4704,Z1331,Z1331⟩,⟨(R Z2167 u108 108),Z6254,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2946,(R Z7197 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z614 u108 108),Z4186,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1502,(R (R Z5153 u36 36) u120 120),Z1502,Z1502⟩,⟨Z2414,Z6754,Z2414,Z2414⟩,⟨Z3179,(R Z7400 u16 16),Z3179,Z3179⟩⟩,⟨⟨Z757,(R (R Z4356 u86 86) u120 120),Z757,Z757⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5443 u86 86),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2584,Z6893,Z2584,Z2584⟩,⟨Z3284,Z7559,Z3284,Z3284⟩⟩,⟨⟨Z985,Z4544,Z985,Z985⟩,⟨(R u101 Z1899 101),Z5752,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2768,Z7012,Z2768,Z2768⟩,⟨Z3619,(R (R Z7797 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3708,Z7849,(R u2 (R u1 Z38 1) 2)⟩,⟨(R u88 Z1034 88),Z4594,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z1971 37),(R Z5788 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2824,Z7045,Z2824,Z2824⟩⟩,⟨⟨Z472,Z4076,Z472,Z472⟩,⟨(R u91 Z1382 91),Z4990,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),Z6548,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2982 121),Z7259,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z671,Z4246,Z671,Z671⟩,⟨Z1527,(R Z5188 u120 120),Z1527,Z1527⟩,⟨Z2463,(R Z6790 u16 16),Z2463,Z2463⟩,⟨Z3204,(R Z7452 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u72 Z811 72),Z4422,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z5504 u86 86) u120 120),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2642,Z6926,Z2642,Z2642⟩,⟨Z3373,(R (R Z7734 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨Z1115,Z4640,Z1115,Z1115⟩,⟨Z2048,Z5852,Z2048,Z2048⟩,⟨Z2870,(R (R Z7121 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u27 Z518 27),Z4126,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),Z5085,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2350 u38 38),Z6678,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3089,(R Z7298 u16 16),Z3089,Z3089⟩⟩,⟨⟨Z703,Z4284,Z703,Z703⟩,⟨Z1553,(R Z5294 u120 120),Z1553,Z1553⟩,⟨(R u121 Z2516 121),Z6843,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3251,(R Z7477 u16 16),Z3251,Z3251⟩⟩,⟨⟨(R Z878 u85 85),(R Z4474 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1815,(R (R Z5613 u36 36) u120 120),Z1815,Z1815⟩,⟨Z2676,Z6950,Z2676,Z2676⟩,⟨Z3446,(R (R Z7753 u44 44) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4676,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2141 u44 44),Z6060,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2932 121),Z7177,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4162,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1455 21),Z5127,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2380,Z6728,Z2380,Z2380⟩,⟨(R u121 Z3143 121),Z7366,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z720,(R Z4328 u86 86),Z720,Z720⟩,⟨(R u91 Z1591 91),Z5401,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,Z6873,Z2568,Z2568⟩,⟨Z3272,Z7525,Z3272,Z3272⟩⟩,⟨⟨(R u27 Z941 27),(R Z4514 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R (R Z5713 u36 36) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),Z6997,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3570,(R (R Z7776 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z393 72) 88),Z3876,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1351,(R Z4714 u120 120),Z1351,Z1351⟩,⟨(R Z2193 u44 44),(R (R (R Z6322 u16 16) u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2950 57),Z7205,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,(R Z4194 u86 86),Z618,Z618⟩,⟨Z1506,Z5158,Z1506,Z1506⟩,⟨Z2424,Z6759,Z2424,Z2424⟩,⟨Z3184,(R Z7405 u16 16),Z3184,Z3184⟩⟩,⟨⟨Z764,(R Z4364 u86 86),Z764,Z764⟩,⟨(R u88 Z1640 88),(R (R Z5454 u36 36) u86 86),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2588,Z6900,Z2588,Z2588⟩,⟨Z3296,Z7688,Z3296,Z3296⟩⟩,⟨⟨(R Z1011 u24 24),Z4552,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1904 101),(R Z5768 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2777 u38 38),(R (R Z7017 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3637,Z7803,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7824 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1019,(R Z4570 u36 36),Z1019,Z1019⟩,⟨(R u101 Z1937 101),(R Z5773 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2800 u120 120),Z7022,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3884,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1356,Z4724,Z1356,Z1356⟩,⟨(R Z2217 u108 108),Z6362,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2955 57),Z7238,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4212,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1511,Z5172,Z1511,Z1511⟩,⟨Z2432,Z6769,Z2432,Z2432⟩,⟨Z3193,(R (R (R Z7437 u16 16) u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨Z771,Z4380,Z771,Z771⟩,⟨(R u88 Z1646 88),(R (R Z5471 u36 36) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2593,Z6909,Z2593,Z2593⟩,⟨Z3306,Z7695,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3722,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4610,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z1995 101),Z5800,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2853 u120 120),(R (R (R Z7075 u16 16) u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z495,Z4096,Z495,Z495⟩,⟨(R u91 Z1389 91),Z5065,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z6560,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7272 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z680,(R Z4256 u86 86),Z680,Z680⟩,⟨Z1536,(R Z5214 u86 86),Z1536,Z1536⟩,⟨Z2475,(R (R Z6799 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3209,(R Z7463 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u72 Z817 72),Z4444,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1762 u66 66),(R Z5548 u36 36),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2648,(R Z6936 u16 16),Z2648,Z2648⟩,⟨Z3384,Z7742,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3778,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1173 u24 24),Z4652,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u121 Z2093 121),(R Z5869 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2884 u24 24),Z7133,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u91 Z546 91),Z4136,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1421 91),(R (R Z5092 u36 36) u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,Z6712,Z2362,Z2362⟩,⟨(R Z3102 u108 108),Z7309,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z709,(R Z4300 u120 120),Z709,Z709⟩,⟨(R u27 Z1564 27),(R Z5363 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2532 121),(R (R Z6856 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3260,(R Z7483 u16 16),Z3260,Z3260⟩⟩,⟨⟨Z901,Z4488,Z901,Z901⟩,⟨Z1856,(R Z5647 u120 120),Z1856,Z1856⟩,⟨Z2687,Z6956,Z2687,Z2687⟩,⟨Z3512,Z7761,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3858,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4686,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2160,(R (R Z6075 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u121 Z2937 121),(R Z7188 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z596,Z4172,Z596,Z596⟩,⟨(R Z1494 u85 85),Z5139,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2388,Z6738,Z2388,Z2388⟩,⟨Z3158,(R (R Z7377 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z735,(R Z4338 u86 86),Z735,Z735⟩,⟨Z1603,Z5409,Z1603,Z1603⟩,⟨Z2577,Z6878,Z2577,Z2577⟩,⟨Z3277,(R (R Z7546 u44 44) u108 108),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z970 91),Z4528,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),Z5736,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2734 101),Z7005,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3593,(R (R Z7781 u44 44) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3670,(R (R Z7829 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u88 Z1027 88),(R Z4578 u36 36),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1941 101),(R Z5778 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2804 u86 86),Z7031,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z441 65),Z4052,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1371 27),Z4732,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2222,Z6494,Z2222,Z2222⟩,⟨(R u121 Z2975 121),Z7245,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z656,Z4224,Z656,Z656⟩,⟨Z1515,Z5177,Z1515,Z1515⟩,⟨Z2437,Z6775,Z2437,Z2437⟩,⟨Z3197,(R Z7442 u16 16),Z3197,Z3197⟩⟩,⟨⟨Z775,Z4400,Z775,Z775⟩,⟨(R u88 Z1650 88),(R Z5481 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2621,Z6914,Z2621,Z2621⟩,⟨(R Z3314 u120 120),(R (R Z7712 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1101 21),Z4620,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2000 101),(R Z5843 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2857 u120 120),(R Z7081 u16 16),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z504,(R Z4106 u120 120),Z504,Z504⟩,⟨(R u91 Z1393 91),Z5077,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,Z6628,Z2329,Z2329⟩,⟨Z3052,Z7278,Z3052,Z3052⟩⟩,⟨⟨Z690,Z4266,Z690,Z690⟩,⟨Z1545,(R Z5248 u36 36),Z1545,Z1545⟩,⟨(R Z2482 u108 108),Z6830,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3233,(R (R (R Z7470 u16 16) u44 44) u108 108),Z3233,Z3233⟩⟩,⟨⟨(R u72 Z821 72),(R Z4454 u120 120),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),Z5596,(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,⟨Z2654,(R Z6941 u16 16),Z2654,Z2654⟩,⟨Z3432,Z7746,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3810,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u88 Z1184 88),Z4662,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u121 Z2106 121),Z5956,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2923 57),Z7141,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4146,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),(R Z5100 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2369,(R Z6716 u16 16),Z2369,Z2369⟩,⟨(R u57 Z3112 57),Z7343,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z713,(R Z4314 u86 86),Z713,Z713⟩,⟨(R u27 Z1571 27),(R Z5377 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2554,(R (R Z6865 u44 44) u108 108),Z2554,Z2554⟩,⟨Z3265,Z7512,Z3265,Z3265⟩⟩,⟨⟨Z924,(R Z4498 u120 120),Z924,Z924⟩,⟨(R Z1865 u108 108),(R (R Z5668 u36 36) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2694 u120 120),(R (R Z6985 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3525,Z7765,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u72 Z381 72),Z3862,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1328,(R Z4696 u120 120),Z1328,Z1328⟩,⟨(R Z2164 u108 108),(R Z6176 u16 16),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2942 121),(R Z7194 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z608,Z4180,Z608,Z608⟩,⟨(R Z1499 u85 85),(R Z5148 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z6746,Z2401,Z2401⟩,⟨Z3173,Z7383,Z3173,Z3173⟩⟩,⟨⟨Z751,(R Z4348 u86 86),Z751,Z751⟩,⟨(R Z1629 u16 16),(R (R Z5433 u36 36) u86 86),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2581,(R Z6886 u16 16),Z2581,Z2581⟩,⟨Z3281,(R (R Z7550 u44 44) u108 108),Z3281,Z3281⟩⟩,⟨⟨(R u91 Z979 91),(R Z4538 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),(R Z5749 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,(R (R Z7009 u44 44) u108 108),Z2753,Z2753⟩,⟨Z3615,Z7789,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3692,Z7842,(R (R u65 Z34 65) u66 66)⟩,⟨Z1031,(R Z4586 u36 36),Z1031,Z1031⟩,⟨(R u37 Z1962 37),(R (R Z5784 u36 36) u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2811,Z7035,Z2811,Z2811⟩⟩,⟨⟨Z455,(R Z4062 u86 86),Z455,Z455⟩,⟨(R u91 Z1379 91),Z4945,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),Z6540,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2979 121),Z7253,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z668,(R Z4238 u120 120),Z668,Z668⟩,⟨Z1519,(R Z5183 u120 120),Z1519,Z1519⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R (R Z6786 u16 16) u44 44) u108 108),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3201,(R Z7448 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R u72 Z808 72),Z4414,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5492 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2632,Z6922,Z2632,Z2632⟩,⟨Z3339,Z7719,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1105 21),Z4632,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5849 u120 120),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2864,Z7089,Z2864,Z2864⟩⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1397 27),Z5082,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨(R Z3075 u44 44),Z7290,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z700,(R Z4274 u36 36),Z700,Z700⟩,⟨(R Z1550 u86 86),(R (R Z5273 u36 36) u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2486 u108 108),Z6840,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3240,(R Z7474 u16 16),Z3240,Z3240⟩⟩,⟨⟨(R u65 Z859 65),Z4468,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1812,Z5606,Z1812,Z1812⟩,⟨Z2662,(R Z6945 u16 16),Z2662,Z2662⟩,⟨Z3437,(R (R Z7750 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4670,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2135,Z6016,Z2135,Z2135⟩,⟨(R u57 Z2929 57),(R (R Z7155 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z586 u16 16),Z4154,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1430 91),Z5120,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2377,Z6725,Z2377,Z2377⟩,⟨(R u121 Z3137 121),Z7358,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z717,(R Z4322 u86 86),Z717,Z717⟩,⟨(R u91 Z1585 91),Z5383,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2563,Z6869,Z2563,Z2563⟩,⟨Z3269,Z7522,Z3269,Z3269⟩⟩,⟨⟨(R (R Z934 u66 66) u86 86),Z4506,(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨(R Z1869 u108 108),Z5696,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2698 u120 120),(R (R Z6994 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3566,Z7771,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),Z3868,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1344,Z4708,Z1344,Z1344⟩,⟨Z2168,Z6256,Z2168,Z2168⟩,⟨(R u57 Z2947 57),(R Z7198 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4188,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1503,(R Z5154 u36 36),Z1503,Z1503⟩,⟨Z2415,Z6756,Z2415,Z2415⟩,⟨Z3180,(R Z7401 u16 16),Z3180,Z3180⟩⟩,⟨⟨Z760,(R Z4358 u86 86),Z760,Z760⟩,⟨(R u88 Z1634 88),(R (R Z5444 u36 36) u86 86),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2585,(R (R Z6894 u44 44) u108 108),Z2585,Z2585⟩,⟨Z3291,Z7561,Z3291,Z3291⟩⟩,⟨⟨Z989,Z4546,Z989,Z989⟩,⟨(R u101 Z1901 101),(R Z5754 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2771,Z7014,Z2771,Z2771⟩,⟨Z3620,(R (R Z7798 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3713,Z7852,(R u2 (R u1 Z39 1) 2)⟩,⟨Z1035,Z4596,Z1035,Z1035⟩,⟨(R u37 Z1972 37),Z5796,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2829,(R (R Z7046 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z475,Z4080,Z475,Z475⟩,⟨(R u91 Z1383 91),Z5003,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z6552,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7265 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z676,Z4248,Z676,Z676⟩,⟨Z1529,(R Z5189 u120 120),Z1529,Z1529⟩,⟨Z2464,Z6795,Z2464,Z2464⟩,⟨Z3205,(R (R (R Z7454 u16 16) u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u72 Z812 72),Z4424,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1752,(R (R Z5505 u86 86) u120 120),Z1752,Z1752⟩,⟨Z2644,Z6927,Z2644,Z2644⟩,⟨Z3376,Z7737,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1148,Z4642,Z1148,Z1148⟩,⟨(R u72 Z2050 72),(R Z5853 u120 120),(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨Z2871,Z7122,Z2871,Z2871⟩⟩,⟨⟨(R u27 Z522 27),Z4128,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),Z5086,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u38 38),Z6684,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3096,(R Z7299 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z704,Z4288,Z704,Z704⟩,⟨(R u27 Z1554 27),(R (R Z5317 u36 36) u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),Z6844,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3252,(R Z7478 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z883,(R Z4476 u36 36),Z883,Z883⟩,⟨Z1817,(R Z5616 u36 36),Z1817,Z1817⟩,⟨Z2677,Z6951,Z2677,Z2677⟩,⟨Z3463,Z7754,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z3829,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4678 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2143 u44 44),Z6062,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2933 121),Z7178,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4164,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1470,(R Z5128 u36 36),Z1470,Z1470⟩,⟨Z2381,Z6730,Z2381,Z2381⟩,⟨(R u121 Z3144 121),(R (R Z7370 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z721,(R (R Z4330 u36 36) u86 86),Z721,Z721⟩,⟨(R u91 Z1592 91),Z5403,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2570,Z6874,Z2570,Z2570⟩,⟨Z3273,Z7528,Z3273,Z3273⟩⟩,⟨⟨(R u27 Z945 27),(R Z4516 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z5716 u36 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6998,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3572,(R (R Z7777 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u72 Z394 72),Z3879,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1352,(R Z4716 u120 120),Z1352,Z1352⟩,⟨(R Z2194 u44 44),(R (R (R Z6324 u16 16) u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2951 57),Z7206,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z621,Z4198,Z621,Z621⟩,⟨Z1507,Z5159,Z1507,Z1507⟩,⟨Z2427,Z6760,Z2427,Z2427⟩,⟨Z3186,(R Z7406 u16 16),Z3186,Z3186⟩⟩,⟨⟨Z765,(R Z4366 u86 86),Z765,Z765⟩,⟨(R u88 Z1641 88),(R Z5457 u86 86),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2589,Z6901,Z2589,Z2589⟩,⟨Z3297,(R (R Z7690 u44 44) u108 108),Z3297,Z3297⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4556 u36 36),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1932 101),(R Z5769 u36 36),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2778 u38 38),(R (R Z7018 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3642,Z7810,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z7825 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u88 Z1021 88),(R Z4572 u36 36),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1938 101),(R Z5774 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7026,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z401 72),Z3885,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1357,Z4726,Z1357,Z1357⟩,⟨(R Z2219 u108 108),Z6364,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2956 57),(R (R Z7241 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z4214 u36 36),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1512,(R Z5174 u120 120),Z1512,Z1512⟩,⟨Z2433,(R (R Z6772 u44 44) u108 108),Z2433,Z2433⟩,⟨Z3194,(R Z7438 u16 16),Z3194,Z3194⟩⟩,⟨⟨Z772,(R Z4384 u36 36),Z772,Z772⟩,⟨(R u88 Z1647 88),(R (R Z5472 u36 36) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2594,(R (R Z6910 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3309,Z7696,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3724,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4612,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u101 Z1996 101),Z5805,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2854 u120 120),(R Z7076 u16 16),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z497,Z4098,Z497,Z497⟩,⟨(R u91 Z1390 91),Z5066,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z6564,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7273 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z681,Z4260,Z681,Z681⟩,⟨Z1538,(R Z5215 u86 86),Z1538,Z1538⟩,⟨Z2476,Z6800,Z2476,Z2476⟩,⟨Z3210,(R Z7467 u16 16),Z3210,Z3210⟩⟩,⟨⟨(R u72 Z818 72),Z4446,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R Z1763 u66 66),(R Z5568 u120 120),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2649,(R Z6938 u16 16),Z2649,Z2649⟩,⟨Z3385,Z7743,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3780,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 Z1180 88),Z4656,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u121 Z2096 121),(R Z5870 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),Z7134,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4140,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),(R Z5093 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,Z6713,Z2365,Z2365⟩,⟨(R Z3103 u108 108),Z7310,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z710,Z4304,Z710,Z710⟩,⟨(R u27 Z1565 27),Z5366,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,Z6862,Z2537,Z2537⟩,⟨Z3262,(R Z7484 u16 16),Z3262,Z3262⟩⟩,⟨⟨Z911,Z4490,Z911,Z911⟩,⟨Z1857,(R Z5659 u120 120),Z1857,Z1857⟩,⟨Z2688,Z6958,Z2688,Z2688⟩,⟨Z3515,Z7762,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3859,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1307,Z4688,Z1307,Z1307⟩,⟨Z2161,(R (R Z6076 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u121 Z2939 121),(R Z7191 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z602,(R Z4174 u120 120),Z602,Z602⟩,⟨(R Z1495 u85 85),Z5141,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2389,Z6740,Z2389,Z2389⟩,⟨Z3160,(R (R Z7379 u44 44) u108 108),Z3160,Z3160⟩⟩,⟨⟨Z739,(R Z4342 u86 86),Z739,Z739⟩,⟨Z1606,(R Z5412 u120 120),Z1606,Z1606⟩,⟨Z2578,Z6879,Z2578,Z2578⟩,⟨Z3278,(R (R Z7547 u44 44) u108 108),Z3278,Z3278⟩⟩,⟨⟨(R u91 Z971 91),Z4530,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1893 101),Z5737,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2738 101),Z7006,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3598,Z7783,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R (R Z7830 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u88 Z1028 88),(R Z4580 u36 36),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1959 37),(R (R Z5779 u36 36) u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7032,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4054,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1372 27),Z4910,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2276,Z6496,Z2276,Z2276⟩,⟨(R u121 Z2976 121),Z7249,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z660,Z4226,Z660,Z660⟩,⟨Z1516,(R Z5179 u120 120),Z1516,Z1516⟩,⟨Z2438,Z6776,Z2438,Z2438⟩,⟨Z3198,(R Z7445 u16 16),Z3198,Z3198⟩⟩,⟨⟨Z776,Z4404,Z776,Z776⟩,⟨(R u88 Z1652 88),(R Z5487 u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2623,Z6916,Z2623,Z2623⟩,⟨(R Z3315 u120 120),(R (R Z7713 u44 44) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3747,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1102 21),Z4624,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2011,Z5845,Z2011,Z2011⟩,⟨Z2860,Z7085,Z2860,Z2860⟩⟩,⟨⟨(R Z506 u66 66),(R Z4108 u120 120),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1394,(R Z5078 u36 36),Z1394,Z1394⟩,⟨Z2333,(R (R Z6640 u44 44) u108 108),Z2333,Z2333⟩,⟨Z3070,Z7279,Z3070,Z3070⟩⟩,⟨⟨Z691,Z4268,Z691,Z691⟩,⟨(R Z1547 u86 86),(R Z5258 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2483 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3234,(R (R (R Z7471 u16 16) u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨Z822,(R Z4456 u120 120),Z822,Z822⟩,⟨Z1799,Z5599,Z1799,Z1799⟩,⟨Z2656,(R Z6942 u16 16),Z2656,Z2656⟩,⟨Z3433,Z7747,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3811,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1200 u85 85),Z4664,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2109 121),Z5968,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2924 57),(R (R Z7145 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4148,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R Z5105 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,Z6721,Z2371,Z2371⟩,⟨(R u57 Z3118 57),(R (R Z7346 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z714,(R Z4316 u86 86),Z714,Z714⟩,⟨(R u27 Z1572 27),(R (R Z5378 u36 36) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2557,(R (R Z6866 u44 44) u108 108),Z2557,Z2557⟩,⟨Z3266,(R (R Z7515 u44 44) u108 108),Z3266,Z3266⟩⟩,⟨⟨(R (R Z930 u66 66) u86 86),(R Z4500 u120 120),(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨(R Z1866 u108 108),(R Z5671 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2695 u120 120),Z6986,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3539,Z7766,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),Z3863,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1329,Z4698,Z1329,Z1329⟩,⟨(R Z2165 u108 108),Z6194,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2944 121),(R (R (R Z7195 u16 16) u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z612,Z4182,Z612,Z612⟩,⟨Z1500,(R Z5150 u36 36),Z1500,Z1500⟩,⟨Z2404,Z6748,Z2404,Z2404⟩,⟨Z3174,Z7387,Z3174,Z3174⟩⟩,⟨⟨Z753,(R Z4352 u86 86),Z753,Z753⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5436 u86 86),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2582,Z6890,Z2582,Z2582⟩,⟨Z3282,Z7552,Z3282,Z3282⟩⟩,⟨⟨(R u91 Z980 91),(R Z4540 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1897 101),Z5750,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2764,Z7010,Z2764,Z2764⟩,⟨Z3616,Z7790,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3694,Z7845,(R u2 (R u1 Z36 1) 2)⟩,⟨(R u88 Z1032 88),(R Z4588 u36 36),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1969 37),(R (R Z5785 u36 36) u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2813,Z7036,Z2813,Z2813⟩⟩,⟨⟨Z459,(R Z4064 u86 86),Z459,Z459⟩,⟨(R u91 Z1380 91),Z4980,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),(R (R Z6542 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2980 121),Z7254,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z669,(R Z4240 u120 120),Z669,Z669⟩,⟨Z1520,Z5184,Z1520,Z1520⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6788 u16 16),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3202,(R Z7449 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z809,Z4416,Z809,Z809⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5493 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z6924,Z2639,Z2639⟩,⟨Z3341,Z7721,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3757,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1113,(R Z4636 u120 120),Z1113,Z1113⟩,⟨(R (R Z2035 u8 8) u38 38),Z5850,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2865,Z7090,Z2865,Z2865⟩⟩,⟨⟨(R Z511 u66 66),Z4122,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1398 27),Z5083,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z6676,Z2345,Z2345⟩,⟨(R Z3076 u44 44),(R Z7293 u16 16),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z701,(R Z4276 u36 36),Z701,Z701⟩,⟨(R Z1551 u86 86),(R Z5276 u36 36),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2487 u108 108),(R (R Z6841 u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3245,(R Z7475 u16 16),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z866 65),Z4470,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1813,(R Z5610 u36 36),Z1813,Z1813⟩,⟨Z2665,Z6948,Z2665,Z2665⟩,⟨Z3441,(R (R Z7751 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3824,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4672,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R Z2138 u44 44),Z6020,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2930 121),Z7165,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4156,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1446,(R Z5123 u120 120),Z1446,Z1446⟩,⟨Z2378,Z6726,Z2378,Z2378⟩,⟨(R u121 Z3138 121),Z7359,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z718,(R Z4324 u86 86),Z718,Z718⟩,⟨(R u91 Z1586 91),Z5388,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2564,Z6871,Z2564,Z2564⟩,⟨Z3270,Z7523,Z3270,Z3270⟩⟩,⟨⟨(R (R Z935 u66 66) u86 86),Z4508,(R (R Z935 u66 66) u86 86),(R (R Z935 u66 66) u86 86)⟩,⟨(R Z1870 u108 108),(R Z5703 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2699 u120 120),Z6995,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3568,Z7774,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u72 Z390 72),Z3874,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1347,(R Z4710 u120 120),Z1347,Z1347⟩,⟨(R Z2169 u108 108),(R Z6296 u16 16),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2948 57),(R Z7199 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4190,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1504,(R Z5155 u36 36),Z1504,Z1504⟩,⟨Z2418,(R (R Z6757 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3181,(R Z7403 u16 16),Z3181,Z3181⟩⟩,⟨⟨Z761,(R Z4360 u86 86),Z761,Z761⟩,⟨Z1635,(R (R Z5450 u86 86) u120 120),Z1635,Z1635⟩,⟨Z2586,Z6896,Z2586,Z2586⟩,⟨Z3293,Z7564,Z3293,Z3293⟩⟩,⟨⟨Z999,Z4548,Z999,Z999⟩,⟨(R u101 Z1902 101),(R Z5759 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2774 u38 38),Z7015,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3633,(R (R Z7800 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3715,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1039,Z4598,Z1039,Z1039⟩,⟨(R u37 Z1973 37),Z5797,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2830,(R (R Z7061 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z478,(R Z4082 u36 36),Z478,Z478⟩,⟨(R u91 Z1385 91),(R Z5020 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),Z6554,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7266,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z677,Z4250,Z677,Z677⟩,⟨Z1530,Z5190,Z1530,Z1530⟩,⟨Z2465,Z6796,Z2465,Z2465⟩,⟨Z3206,(R Z7457 u16 16),Z3206,Z3206⟩⟩,⟨⟨Z813,Z4428,Z813,Z813⟩,⟨Z1755,(R Z5507 u86 86),Z1755,Z1755⟩,⟨Z2645,Z6931,Z2645,Z2645⟩,⟨Z3378,Z7738,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3763,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u21 Z1160 21),Z4644,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u72 Z2055 72),Z5854,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2873,Z7129,Z2873,Z2873⟩⟩,⟨⟨(R u27 Z531 27),(R Z4130 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),(R Z5089 u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2353 u38 38),Z6688,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3099 u108 108),(R (R (R Z7300 u16 16) u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z705,Z4290,Z705,Z705⟩,⟨(R u27 Z1558 27),Z5341,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),Z6847,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3257,(R Z7480 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z894,Z4480,Z894,Z894⟩,⟨Z1847,Z5633,Z1847,Z1847⟩,⟨Z2681,(R (R Z6952 u44 44) u108 108),Z2681,Z2681⟩,⟨Z3508,Z7755,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z3830,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4680 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2148,Z6064,Z2148,Z2148⟩,⟨(R u121 Z2934 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4166,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1476,Z5131,Z1476,Z1476⟩,⟨Z2382,(R Z6733 u16 16),Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z7371,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z722,(R (R Z4332 u36 36) u86 86),Z722,Z722⟩,⟨(R u91 Z1596 91),(R Z5404 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2571,Z6875,Z2571,Z2571⟩,⟨Z3274,Z7529,Z3274,Z3274⟩⟩,⟨⟨(R u27 Z954 27),Z4520,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z5733,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7000,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3575,(R (R Z7778 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z395 72) 88),Z3880,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1353,(R Z4718 u120 120),Z1353,Z1353⟩,⟨Z2207,(R Z6328 u16 16),Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7207,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z622,Z4204,Z622,Z622⟩,⟨Z1508,Z5163,Z1508,Z1508⟩,⟨Z2429,Z6761,Z2429,Z2429⟩,⟨Z3187,(R Z7408 u16 16),Z3187,Z3187⟩⟩,⟨⟨Z766,(R Z4368 u86 86),Z766,Z766⟩,⟨(R u88 Z1643 88),(R Z5462 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2590,(R Z6902 u16 16),Z2590,Z2590⟩,⟨Z3300,Z7691,Z3300,Z3300⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4560 u36 36),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1933 101),(R (R Z5770 u36 36) u120 120),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2779 u38 38),(R (R Z7019 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3644,(R (R Z7818 u44 44) u108 108),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32979 ok32979)
