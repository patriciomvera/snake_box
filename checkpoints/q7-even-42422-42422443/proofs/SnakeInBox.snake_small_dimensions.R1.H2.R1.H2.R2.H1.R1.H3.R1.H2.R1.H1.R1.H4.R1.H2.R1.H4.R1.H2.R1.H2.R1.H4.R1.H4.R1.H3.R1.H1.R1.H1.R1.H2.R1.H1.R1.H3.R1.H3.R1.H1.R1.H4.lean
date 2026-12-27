import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s16390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 90170288537626) (lf 57349) (lf 57349)) (lf 26941189349391) (lf 13134604257418382426148) (lf 3416479)) (node (node (lf 11610988677) (lf 120958090969136) (lf 11610988677) (lf 11610988677)) (lf 1564823) (lf 2007267) (lf 9529876494)) (node (lf 101165338640532) (lf 581699) (lf 1157564758855909568) (lf 16577839214)) (node (lf 8412526040113556504708) (lf 14295916693) (lf 3178821) (lf 792710505600253964))) (node (node (node (lf 1335443) (lf 90165322530852) (lf 1335443) (lf 1335443)) (lf 1071961176664227982) (lf 1108012517094375590) (lf 954858788983832622)) (node (node (lf 1441932) (lf 120959433146436) (lf 1441932) (lf 1441932)) (lf 105016045559963) (lf 974935) (lf 90165322604580)) (node (lf 121508719730843) (lf 126458200121478) (lf 3293453) (lf 5369053192)) (node (lf 22542605918217) (lf 136353804877976) (lf 3178833) (lf 8191345237617185357836))) (node (node (node (lf 13221798021) (lf 1071946878650286116) (lf 13221798021) (lf 13221798021)) (lf 16174686377) (lf 1135039063399366828) (lf 103366105989128)) (node (node (lf 10182981044251920580612) (lf 130855172161606) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 9298023808194401697964) (lf 68727732019261) (lf 12617932860)) (node (lf 105014032031887) (lf 1941701) (lf 3326235) (lf 130849266335752)) (node (lf 26941055131685) (lf 138553297895580) (lf 3318163) (lf 103363622961166))) (node (node (node (lf 22541666164743) (lf 1062958370958917674) (lf 22541666164743) (lf 22541666164743)) (lf 103916265447589) (lf 62129856946257) (lf 891789700019830796)) (node (node (lf 5838659591) (lf 1153051255569743952) (lf 5838659591) (lf 5838659591)) (lf 1581121) (lf 139104127525053) (lf 1466448)) (node (lf 15235063971) (lf 1513271052884099144) (lf 3211569) (lf 738667307521572876)) (node (lf 33538124849165) (lf 761937) (lf 3309933) (lf 103364025614356)))) (node (node (node (node (lf 155655) (lf 891797393983979546) (lf 155655) (lf 155655)) (lf 61027123585067) (lf 1099008066820260036) (lf 6346436649659320827928)) (node (node (lf 1171471) (lf 12617121852) (lf 1171471) (lf 1171471)) (lf 4362543145) (lf 2056371) (lf 12013699092)) (node (lf 10404368998033136959498) (lf 11953868501719538221060) (lf 3252619) (lf 9395339272)) (node (lf 3154452519) (lf 14295802005) (lf 3293509) (lf 8707709956493916209164))) (node (node (node (lf 2483101701) (lf 8707655926492527198244) (lf 2483101701) (lf 2483101701)) (lf 62125695672361) (lf 7315742763) (lf 864793393506025530)) (node (node (lf 1812127763) (lf 140750642741316) (lf 1812127763) (lf 1812127763)) (lf 1126004372998078618) (lf 2023639) (lf 11006828580)) (node (lf 990895282651873420) (lf 44535120453641) (lf 3244303) (lf 12616957960)) (node (lf 31339370061833) (lf 6241869851) (lf 3342673) (lf 8707863078881247084556))) (node (node (node (lf 1543577607) (lf 9445723847825856102436) (lf 1543577607) (lf 1543577607)) (lf 417827) (lf 69826438291503) (lf 16576544776)) (node (node (lf 99516071190675) (lf 999920069864292432) (lf 99516071190675) (lf 99516071190675)) (lf 4362592315) (lf 68727329366077) (lf 999906881429028932)) (node (lf 122608365592719) (lf 1941645) (lf 3227941) (lf 15972810760)) (node (lf 33538124898341) (lf 6376054815) (lf 3375461) (lf 9530114062))) (node (node (node (lf 9740205152082650513412) (lf 129749620490282) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 103915996881045) (lf 70926084186193) (lf 990868891822161932)) (node (node (lf 14429642899) (lf 129757136912476) (lf 14429642899) (lf 14429642899)) (lf 8657575997) (lf 9445872510601273245884) (lf 129750358917200)) (node (lf 29139809902627) (lf 5839151123) (lf 3424565) (lf 7305649320498383061004)) (node (lf 103915728511141) (lf 7181475939) (lf 3309935) (lf 108861583835156)))) (node (node (node (node (lf 548883) (lf 1062934181703188506) (lf 548883) (lf 548883)) (lf 91277957943850287122137102) (lf 1099008066820014244) (lf 864783497901375528)) (node (node (lf 10671480967) (lf 130854501072956) (lf 10671480967) (lf 10671480967)) (lf 12953526441) (lf 7852564533) (lf 882803943590625306)) (node (lf 86871888846994) (lf 1630279) (lf 3178761) (lf 882786895388639240)) (node (lf 15503532199) (lf 14967038163) (lf 3227975) (lf 891789697402585100))) (node (node (node (lf 4630618117) (lf 107763145932836) (lf 4630618117) (lf 4630618117)) (lf 11879702701) (lf 1941613) (lf 1135033560404557926)) (node (node (lf 10403094675) (lf 1062958370958999622) (lf 10403094675) (lf 10403094675)) (lf 33539064504365) (lf 8389615707) (lf 5369126954)) (node (lf 2080595983) (lf 745551) (lf 3522835) (lf 13153894408)) (node (lf 828759099802173604) (lf 6107586587) (lf 3490133) (lf 9445795892225754628108))) (node (node (node (lf 4764852231) (lf 140748495257636) (lf 4764852231) (lf 4764852231)) (lf 1466531) (lf 140203773452463) (lf 806225706555179020)) (node (node (lf 7822230220957885309074) (lf 1153042459476590672) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953575611) (lf 141304224768189) (lf 1153029268759904324)) (node (lf 253977) (lf 5436465167) (lf 3457321) (lf 666609716033650700)) (node (lf 59927477723179) (lf 14967029918) (lf 3408231) (lf 8781641049076476379150))) (node (node (node (lf 122891) (lf 14898937898) (lf 122891) (lf 122891)) (lf 1515699) (lf 141303419363565) (lf 9396215820)) (node (node (lf 1253401) (lf 130856782774366) (lf 1253401) (lf 1253401)) (lf 141300197728441) (lf 141304358887647) (lf 14765416540)) (node (lf 55528894308389) (lf 51132995625029) (lf 3424567) (lf 8707601870102859120652)) (node (lf 130304812916909) (lf 15504007331) (lf 3473779) (lf 1062930883168305172)))) (node (node (node (node (lf 1204357) (lf 129752707727386) (lf 1204357) (lf 1204357)) (lf 105015240155279) (lf 13208400242012121219110) (lf 864785696924631084)) (node (node (lf 11879440525) (lf 990899676335702084) (lf 11879440525) (lf 11879440525)) (lf 67624059232299) (lf 16443416757) (lf 16577151002)) (node (lf 86322065875085) (lf 98531217821732469624815622) (lf 3178765) (lf 882795691481792520)) (node (lf 15503581351) (lf 14430036119) (lf 3244363) (lf 999876089399083020))) (node (node (node (lf 10000375941) (lf 990882084149657636) (lf 10000375941) (lf 10000375941)) (lf 11879686313) (lf 13429788193594314408036) (lf 7379481350381815316524)) (node (node (lf 7748434236364146507923) (lf 9445723866517553774662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11658900736126696767532) (lf 17114833147) (lf 2023466)) (node (lf 4228112399) (lf 876611) (lf 3162395) (lf 120952453726216)) (node (lf 90068884532267570048622602) (lf 8389369947) (lf 3473751) (lf 90169483231246))) (node (node (node (lf 13355835527) (lf 107757508788266) (lf 13355835527) (lf 13355835527)) (lf 33538661720085) (lf 1144046262788341934) (lf 846753703746043916)) (node (node (lf 2080579607) (lf 15838576720) (lf 2080579607) (lf 2080579607)) (lf 17114325179) (lf 141304224653533) (lf 1112510067527876678)) (node (lf 6644080675) (lf 7449862223) (lf 3309867) (lf 693631313797922828)) (node (lf 59926672416805) (lf 8657821789) (lf 3178861) (lf 738671708118220820))) (node (node (node (lf 147335430619140) (lf 1071986461069115434) (lf 147335430619140) (lf 147335430619140)) (lf 1564851) (lf 974965) (lf 1071933684510515212)) (node (lf 3825410069) (lf 1153027620231151800) (lf 9445881521099734106302) (lf 16577708126)) (node (lf 6641602578041397330052) (lf 64327672045589) (lf 3309885) (lf 891789696731267084)) (node (lf 130304812884109) (lf 55531981545509) (lf 3449251) (lf 122055723565076))))) (node (node (node (node (node (lf 155653) (lf 84667764391962) (lf 155653) (lf 155653)) (lf 61026184060971) (lf 125909316706469) (lf 3383707)) (node (node (lf 11611119757) (lf 891816085681651772) (lf 11611119757) (lf 11611119757)) (lf 9076653869361316282518) (lf 2007251) (lf 9530433550)) (node (lf 1269787) (lf 811075) (lf 1157563659344281792) (lf 882782497342062600)) (node (lf 8412526040113757855876) (lf 121510330785941) (lf 3195205) (lf 96766418878476))) (node (node (node (lf 89070240841860) (lf 11006197796) (lf 89070240841860) (lf 89070240841860)) (lf 1450033) (lf 9076870067985174806694) (lf 1135002774078980142)) (node (node (lf 1204243) (lf 122058944790596) (lf 1204243) (lf 1204243)) (lf 138001394393243) (lf 2040055) (lf 90167940087844)) (node (lf 103914386137229) (lf 1646665) (lf 3326221) (lf 344072)) (node (lf 26940786663433) (lf 6376104027) (lf 3211601) (lf 120955675049996))) (node (node (node (lf 882795696851353733) (lf 1153011673150914596) (lf 882795696851353733) (lf 882795696851353733)) (lf 16174817457) (lf 1957999) (lf 107764152565768)) (node (node (lf 10182981059645284720658) (lf 140750776959046) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 9298023808194401632412) (lf 70926889492573) (lf 16577429564)) (node (lf 122606218076303) (lf 1613965) (lf 3211553) (lf 14764703752)) (node (lf 33538393350187) (lf 1826911) (lf 3514795) (lf 107761669537806))) (node (node (node (lf 40134926082057) (lf 120952453726250) (lf 40134926082057) (lf 40134926082057)) (lf 103916265447573) (lf 62129856946225) (lf 76971183071244)) (node (node (lf 10268893331) (lf 1153052355081388112) (lf 10268893331) (lf 10268893331)) (lf 4362592317) (lf 9445872513900345131196) (lf 974928)) (node (lf 15235080355) (lf 5839167571) (lf 3309873) (lf 6493992581253686394892)) (node (lf 59927477723173) (lf 1056861) (lf 3342701) (lf 107762072190996)))) (node (node (node (node (lf 286727) (lf 108861986488346) (lf 286727) (lf 286727)) (lf 61026049810447) (lf 1099008066820260004) (lf 1134993977985957918)) (node (node (lf 9961593097067773902854) (lf 120958896275516) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 3825541145) (lf 1859763) (lf 16577101844)) (node (lf 10404369013426501148682) (lf 11953940559313576148996) (lf 3318163) (lf 792711602964119560)) (node (lf 6912548903) (lf 9003002017000365523092) (lf 3342661) (lf 8781496932788888633356))) (node (node (node (lf 4630585349) (lf 8117414159328276348964) (lf 4630585349) (lf 4630585349)) (lf 11216124826914795126824) (lf 8255299691) (lf 1135009371148746810)) (node (node (lf 5570256915) (lf 990900775847329862) (lf 5570256915) (lf 5570256915)) (lf 1548349) (lf 16712114361) (lf 16577232932)) (node (lf 990895282651824268) (lf 44535120437257) (lf 3260687) (lf 891820483057057800)) (node (lf 10920724719606218145828) (lf 6376087635) (lf 3375445) (lf 129751768203276))) (node (node (node (lf 2617319431) (lf 122056797306916) (lf 2617319431) (lf 2617319431)) (lf 417811) (lf 110621361578709332567834702) (lf 120958292295688)) (node (node (lf 99516339626131) (lf 14764703824) (lf 99516339626131) (lf 99516339626131)) (lf 4362592303) (lf 68726792364093) (lf 13154803780)) (node (lf 855771350710796430) (lf 5436465223) (lf 3309861) (lf 17180917768)) (node (lf 24741897609229) (lf 69825364451415) (lf 3391845) (lf 1071934784022380558))) (node (node (node (lf 9740205152083657170950) (lf 130849266335786) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 134702859460757) (lf 70926084186161) (lf 999897532962947084)) (node (node (lf 10671546503) (lf 130856648556636) (lf 10671546503) (lf 10671546503)) (lf 96718788228421268288241712) (lf 2089087) (lf 130849870561360)) (node (lf 55528088969251) (lf 14430134419) (lf 3473717) (lf 738667310071709708)) (node (lf 97318390243469) (lf 6778806307) (lf 3482023) (lf 8707754996888236507156)))) (node (node (node (node (lf 548899) (lf 1071941381092147226) (lf 548899) (lf 548899)) (lf 91277957943849737030778894) (lf 1892455) (lf 783720903631814700)) (node (node (lf 11745222791) (lf 140750105870396) (lf 11745222791) (lf 11745222791)) (lf 1531963) (lf 7852433461) (lf 84667764465690)) (node (lf 102265185861787) (lf 98531217821735768226848834) (lf 3211529) (lf 81369229328392)) (node (lf 11745419427) (lf 14430134471) (lf 3342663) (lf 108861046964236))) (node (node (node (lf 2483200005) (lf 891802891542118436) (lf 2483200005) (lf 2483200005)) (lf 11879702697) (lf 62129722712165) (lf 1135039057962696816)) (node (node (lf 14161191059) (lf 1071965570347958342) (lf 14161191059) (lf 14161191059)) (lf 68723570860085) (lf 8389615675) (lf 120954265763882)) (node (lf 4228112411) (lf 876623) (lf 3195157) (lf 108857020432392)) (node (lf 101166882300070) (lf 8255135771) (lf 3539285) (lf 666610815545278478))) (node (node (node (lf 4764917767) (lf 1062946276330831914) (lf 4764917767) (lf 4764917767)) (lf 1466515) (lf 139654084813030) (lf 738667308125552652)) (node (node (lf 7822230218758660702340) (lf 14898937936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953575583) (lf 139105067049149) (lf 135802974240838)) (node (lf 158333969612824) (lf 6375989319) (lf 3162411) (lf 81373255860236)) (node (lf 59926403964941) (lf 17047478430) (lf 3457383) (lf 129751902421006))) (node (node (node (lf 221195) (lf 15838576682) (lf 221195) (lf 221195)) (lf 1564857) (lf 132507192107185) (lf 1062926485121556492)) (node (node (lf 1677910037) (lf 140752387571806) (lf 1677910037) (lf 1677910037)) (lf 141300197728433) (lf 141304358887615) (lf 14764925020)) (node (lf 88253503491431971867082756) (lf 46734814781461) (lf 3522871) (lf 8781388846397831544844)) (node (lf 103915460010125) (lf 126459139874978) (lf 3506547) (lf 1071938082557263892)))) (node (node (node (node (lf 1335429) (lf 130852219371546) (lf 1335429) (lf 1335429)) (lf 131403519221903) (lf 131407143526599) (lf 954857689472204844)) (node (node (lf 1163404) (lf 999906875724660804) (lf 1163404) (lf 1163404)) (lf 67624059232283) (lf 9298276040562678857908) (lf 98417296883748)) (node (lf 103914386186389) (lf 126458200129735) (lf 3195149) (lf 90165322481672)) (node (lf 15503515783) (lf 14430150809) (lf 3260747) (lf 9395896332))) (node (node (node (lf 11074117765) (lf 999889283538616356) (lf 11074117765) (lf 11074117765)) (lf 12953460909) (lf 13429734148749317144620) (lf 9298023798844391161900)) (node (node (lf 1220629) (lf 122059079008326) (lf 1220629) (lf 1220629)) (lf 11658900736126696718380) (lf 16980598971) (lf 12013928496)) (node (lf 6375596047) (lf 876635) (lf 3195163) (lf 122052099571720)) (node (lf 90068884532266470469812234) (lf 68725718605909) (lf 3490135) (lf 78070694625294))) (node (node (node (lf 13355901063) (lf 13153894442) (lf 13355901063) (lf 13355901063)) (lf 93091568025198314593337380) (lf 139654017630382) (lf 882803942651101196)) (node (node (lf 5838675991) (lf 15972810832) (lf 5838675991) (lf 5838675991)) (lf 12819226783) (lf 141304224653501) (lf 13289021510)) (node (lf 2886000675) (lf 6375989263) (lf 3326251) (lf 8117261023746805940236)) (node (lf 33538393350157) (lf 778333) (lf 3195245) (lf 90169885884436))) (node (node (node (lf 1206988890263601156) (lf 107763951239216) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1466535) (lf 811091) (lf 1071955127001006092)) (node (lf 3825410057) (lf 1153027620231151792) (lf 9445881521099733975230) (lf 15839158380)) (node (lf 8412526040113757855906) (lf 64327135043605) (lf 3350935) (lf 76971182997516)) (node (lf 1433647) (lf 64328745918533) (lf 3187075) (lf 129752305074196))))) (node (node (node (node (node (lf 286725) (lf 10335109146) (lf 286725) (lf 286725)) (lf 61026184060943) (lf 130307497435301) (lf 756690509506084888)) (node (node (lf 1286285) (lf 108864268189756) (lf 1286285) (lf 1286285)) (lf 4362543157) (lf 2056439) (lf 882803943187972116)) (node (lf 50031738707987) (lf 1613893) (lf 3162371) (lf 891789696731021320)) (node (lf 1368103) (lf 16443482325) (lf 3227973) (lf 8707655913298387664908))) (node (node (node (lf 872488965) (lf 1062939679261016100) (lf 872488965) (lf 872488965)) (lf 62125695688745) (lf 7449976939) (lf 837768497206870068)) (node (node (lf 1543675923) (lf 129755526299716) (lf 1543675923) (lf 1543675923)) (lf 855787295844221082) (lf 2089207) (lf 11006271524)) (node (lf 121508719730837) (lf 44535120453701) (lf 3162383) (lf 882802288551657480)) (node (lf 26940786647049) (lf 6241869907) (lf 3244369) (lf 8707854071681992327180))) (node (node (node (lf 1105927) (lf 120957285662756) (lf 1105927) (lf 1105927)) (lf 434227) (lf 62129856929895) (lf 5369126920)) (node (node (lf 10182981059645083369476) (lf 8781713137456840015942) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 9298010295745849426076) (lf 70926889492541) (lf 891820490371940420)) (node (lf 122608365592731) (lf 1941725) (lf 3277089) (lf 14898937864)) (node (lf 26941055131661) (lf 6376087639) (lf 3228003) (lf 891790796914212878))) (node (node (node (lf 9740061028098481635332) (lf 122052099571754) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 101716973625493) (lf 70926084202577) (lf 76973800554508)) (node (node (lf 10671562903) (lf 122060555403356) (lf 10671562903) (lf 10671562903)) (lf 4362575929) (lf 9445872513899808129212) (lf 2023504)) (node (lf 1017911383462019235) (lf 6107603027) (lf 3326257) (lf 6936714439023520940044)) (node (lf 59926403915789) (lf 1056849) (lf 3211631) (lf 891794095449096212)))) (node (node (node (node (lf 548871) (lf 990876586591518746) (lf 548871) (lf 548871)) (lf 61026049777679) (lf 1062975421309026468) (lf 783718704608559144)) (node (node (lf 9961593105863866925062) (lf 122058407919676) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 12416622761) (lf 9224480056518695862450) (lf 806234503587856410)) (node (lf 10404369013426299748362) (lf 11953940565910645915652) (lf 3326211) (lf 9529573384)) (node (lf 6912598055) (lf 1761367) (lf 3162439) (lf 8191237151226128269324))) (node (node (node (lf 1409392645) (lf 103365099356196) (lf 1409392645) (lf 1409392645)) (lf 11216124835161333678124) (lf 7449960491) (lf 1135012669683630144)) (node (node (lf 82814444134824463330082835) (lf 999907975236288582) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738222026805) (lf 17249018041) (lf 103366105989162)) (node (lf 1302559) (lf 13490512069) (lf 3326223) (lf 107757508788232)) (node (lf 97318121824421) (lf 8255168603) (lf 3391829) (lf 130851279847436))) (node (node (node (lf 4764803079) (lf 129753378816036) (lf 4764803079) (lf 4764803079)) (lf 1482931) (lf 110620845065368920025317422) (lf 1466376)) (node (node (lf 6641530511650192507012) (lf 1062970465587003472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228341807) (lf 114852675792889672658288700) (lf 1062957276212330564)) (node (lf 999903581552459926) (lf 6376005711) (lf 3375401) (lf 78074720927756)) (node (lf 59926403964965) (lf 140202699579551) (lf 3457381) (lf 1152999578523009038))) (node (node (node (lf 9740205152083657170948) (lf 140746078945322) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 9002857885867424759956) (lf 62129722499121) (lf 9395658764)) (node (node (lf 14429708439) (lf 140752253354076) (lf 14429708439) (lf 14429708439)) (lf 141300197744829) (lf 141304358985967) (lf 135805658841168)) (node (lf 55528357404707) (lf 117661972979858) (lf 3359031) (lf 8117306059743079727116)) (node (lf 130304007577765) (lf 106993846205060452603936802) (lf 3359091) (lf 999880487445594132)))) (node (node (node (node (lf 77978150488493595035746308) (lf 120956614574106) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 97318524477583) (lf 61029808365639) (lf 810742501396086828)) (node (node (lf 11745353871) (lf 891820483728162884) (lf 11745353871) (lf 11745353871)) (lf 34638710399019) (lf 16980582645) (lf 84670381948954)) (node (lf 102265051635858) (lf 98530627489893313900199942) (lf 3227913) (lf 9932275720)) (node (lf 15503515811) (lf 14967038151) (lf 3162443) (lf 8707754992490189996044))) (node (node (node (lf 4630683653) (lf 108862657576996) (lf 4630683653) (lf 4630683653)) (lf 12953460911) (lf 59930565189677) (lf 1144052854287220860)) (node (node (lf 10403111059) (lf 1153030364848586822) (lf 10403111059) (lf 10403111059)) (lf 35738221977645) (lf 8523833435) (lf 135804450734122)) (node (lf 6375596059) (lf 647179) (lf 3227925) (lf 13288128520)) (node (lf 90067113590792198824411146) (lf 1810525) (lf 3359063) (lf 81373390077966))) (node (node (node (lf 10134610055) (lf 891816085010481194) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 131957436235950) (lf 738667312688955404)) (node (node (lf 7822230220957683957892) (lf 1062971565098647632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819325103) (lf 141304224719069) (lf 990900775847247923)) (node (lf 1335331) (lf 7449731143) (lf 3195179) (lf 6936669403027247153164)) (node (lf 33538393350181) (lf 139652943757470) (lf 3506535) (lf 84672327663636))) (node (node (node (lf 352267) (lf 15972810794) (lf 352267) (lf 352267)) (lf 1515687) (lf 141303419363505) (lf 1062947927746248716)) (node (node (lf 1677910025) (lf 130857722298476) (lf 1677910025) (lf 1677910025)) (lf 141300197695665) (lf 140204578824415) (lf 1071977665580089436)) (node (lf 88255274378863047984037892) (lf 64327672045637) (lf 3178813) (lf 792710503452721164)) (node (lf 130304812884133) (lf 1876069) (lf 3539315) (lf 120956211920916)))) (node (node (node (node (lf 1204359) (lf 8781713113267584204826) (lf 1204359) (lf 1204359)) (lf 131404458745999) (lf 131407143297191) (lf 1026915283510263852)) (node (node (lf 11812323468) (lf 13153992772) (lf 11812323468) (lf 11812323468)) (lf 34638576050203) (lf 1040503) (lf 846775147242684452)) (node (lf 121506572230805) (lf 117661167575174) (lf 3244301) (lf 11006148616)) (node (lf 8486285992611741450374) (lf 14295834777) (lf 3293515) (lf 1062926485121794060))) (node (node (node (lf 11074183301) (lf 11006509092) (lf 11074183301) (lf 11074183301)) (lf 16174686381) (lf 13429788193594314407980) (lf 98416625664008)) (node (node (lf 46732801155093) (lf 8707863110767084290118) (lf 46732801155093) (lf 46732801155093)) (lf 139100905971869) (lf 17114816699) (lf 882808893070671932)) (node (lf 87421577519247) (lf 12175328519692063621130) (lf 3277083) (lf 655368)) (node (lf 90068884532267569981440010) (lf 1567320846287716436) (lf 3539287) (lf 9529802766))) (node (node (node (lf 13356032135) (lf 108857020432426) (lf 13356032135) (lf 13356032135)) (lf 93091568025198314593337364) (lf 1974385) (lf 891789696731340812)) (node (node (lf 5838659603) (lf 17180917840) (lf 5838659603) (lf 5838659603)) (lf 17114325167) (lf 141304224522429) (lf 120954265763920)) (node (lf 6644129827) (lf 7449731087) (lf 3440943) (lf 84671790792716)) (node (lf 59927477755949) (lf 778321) (lf 3244397) (lf 81369229508628))) (node (node (node (lf 147337511018506) (lf 8707746005082144538672) (lf 147337511018506) (lf 147337511018506)) (lf 1466519) (lf 111830139851395718072385586) (lf 1071933685114978316)) (node (lf 10268893333) (lf 1153027620096901296) (lf 141304359002361) (lf 16577822828)) (node (lf 8412490009117514285188) (lf 12544308438262509879316) (lf 3408193) (lf 9395585036)) (node (lf 26941189349415) (lf 59930162274341) (lf 3219847) (lf 130851816718356))))) (node (node (node (node (node (lf 90119) (lf 882790194729222170) (lf 90119) (lf 90119)) (lf 61026049810471) (lf 134705543946405) (lf 774704908015599640)) (node (node (lf 1417357) (lf 8707755018878469062716) (lf 1417357) (lf 1417357)) (lf 3825639465) (lf 2056419) (lf 990890334245060628)) (node (lf 10404224882845061103626) (lf 55531042054213) (lf 3227907) (lf 76971182751752)) (node (lf 2751782947) (lf 14832803989) (lf 3260741) (lf 8117414146134136815628))) (node (node (node (lf 1409359877) (lf 96768029491236) (lf 1409359877) (lf 1409359877)) (lf 62126769446959) (lf 7315742819) (lf 864790094971142196)) (node (node (lf 1812111379) (lf 130855037943876) (lf 1812111379) (lf 1812111379)) (lf 1126004373065261234) (lf 2023655) (lf 12013830180)) (node (lf 990878240020267148) (lf 40136939708425) (lf 3211535) (lf 11811553288)) (node (lf 31338833158153) (lf 8255152219) (lf 3293521) (lf 122055186694156))) (node (node (node (lf 1006706695) (lf 8707854084876131860516) (lf 1006706695) (lf 1006706695)) (lf 483379) (lf 62129856897071) (lf 7986610184)) (node (node (lf 10182981059645284720644) (lf 9445795924111591833670) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 9298023808193998979228) (lf 70926889361469) (lf 107760126132292)) (node (lf 122606218043535) (lf 1810573) (lf 3195173) (lf 15838576648)) (node (lf 59926672416811) (lf 6376087583) (lf 3342691) (lf 990869989521752078))) (node (node (node (lf 9740205143286557491204) (lf 655402) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 134702591025301) (lf 62129856716849) (lf 990868890009886732)) (node (node (lf 10671546515) (lf 9445732885811436437596) (lf 10671546515) (lf 10671546515)) (lf 4362575921) (lf 9335178535360133824700) (lf 129749620490291)) (node (lf 1351717) (lf 6107619411) (lf 3391797) (lf 7231862344203410636812)) (node (lf 59927477723149) (lf 6913040483) (lf 3285391) (lf 8117459186528457113620)))) (node (node (node (node (lf 286739) (lf 10335420442) (lf 286739) (lf 286739)) (lf 61027123585039) (lf 1099004218327990436) (lf 837761900137103400)) (node (node (lf 9961593105864873598986) (lf 129754989428796) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12416622745) (lf 7852564565) (lf 846775146571595802)) (node (lf 837756402579759250) (lf 1026937276696404100) (lf 3383707) (lf 1062927584632881160)) (node (lf 11745435815) (lf 12618104422856248672278) (lf 3211591) (lf 107761535320076))) (node (node (node (lf 2483134469) (lf 882795692287361060) (lf 2483134469) (lf 2483134469)) (lf 11216124835161333661736) (lf 8255266859) (lf 1135032460892930148)) (node (node (lf 10134659219) (lf 13288210502) (lf 10134659219) (lf 10134659219)) (lf 35738222026797) (lf 1153058410315284664) (lf 107764152565802)) (node (lf 2080595991) (lf 13490503876) (lf 3391763) (lf 999906875724562440)) (node (lf 101716705222821) (lf 6376087579) (lf 3473749) (lf 140746884644876))) (node (node (node (lf 1543626759) (lf 130852890460196) (lf 1543626759) (lf 1543626759)) (lf 1532083) (lf 110621361574202983892762670) (lf 2023432)) (node (node (lf 7822122132367603810436) (lf 1071977664975962192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243487) (lf 141304224768221) (lf 1071964475467087940)) (node (lf 999903581552427150) (lf 7449747535) (lf 3408169) (lf 666609713483513868)) (node (lf 33538124898317) (lf 17047478486) (lf 3359079) (lf 120955809267726))) (node (node (node (lf 106507) (lf 14764703786) (lf 106507) (lf 106507)) (lf 93696104730989123072213014) (lf 70926083956785) (lf 12013633548)) (node (node (lf 7895918115861830975622) (lf 129757271130206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 141300197744817) (lf 141304358985951) (lf 14764703795)) (node (lf 55528357437477) (lf 1744981) (lf 3408183) (lf 90169349013516)) (node (lf 103915728511117) (lf 15504023779) (lf 3391859) (lf 9932767252)))) (node (node (node (node (lf 1106053) (lf 122056126218266) (lf 1106053) (lf 1106053)) (lf 131403519221927) (lf 61029808136231) (lf 837764099160358956)) (node (node (lf 95668115988614) (lf 108864805060676) (lf 95668115988614) (lf 95668115988614)) (lf 33539064422427) (lf 16443547861) (lf 12013748250)) (node (lf 102265185853586) (lf 98531217785703672605851654) (lf 3326217) (lf 84667764260872)) (node (lf 11745419399) (lf 14967038103) (lf 3195211) (lf 990868890010124300))) (node (node (node (lf 4630814725) (lf 8707755005684329529380) (lf 4630814725) (lf 4630814725)) (lf 16174686383) (lf 62129722662957) (lf 7084324435803647606824)) (node (node (lf 14161240211) (lf 120959567364166) (lf 14161240211) (lf 14161240211)) (lf 68723839311925) (lf 8255135803) (lf 1466410)) (node (lf 2080563215) (lf 745539) (lf 3277077) (lf 1062958370958917640)) (node (lf 90068884478223274941366282) (lf 6241869909) (lf 3408215) (lf 693632413309550606))) (node (node (node (lf 11208351879) (lf 12616957994) (lf 11208351879) (lf 11208351879)) (lf 33538930286613) (lf 139654084812974) (lf 846753699786547212)) (node (node (lf 7822230220957885309060) (lf 1071978764487606352) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819325087) (lf 141304224719037) (lf 990900777659367494)) (node (lf 2885984291) (lf 5302181903) (lf 3244331) (lf 7231817308207136849932)) (node (lf 26941055082509) (lf 6376104017) (lf 3539303) (lf 7231862348601457147924))) (node (node (node (lf 1155085) (lf 17180917802) (lf 1155085) (lf 1155085)) (lf 1515671) (lf 141303419347121) (lf 1062926485860220940)) (node (node (lf 1677893641) (lf 140753327095916) (lf 1677893641) (lf 1677893641)) (lf 869299194305118384) (lf 140203773386943) (lf 14899634270)) (node (lf 88255274414894044026257412) (lf 51132995510293) (lf 3277117) (lf 882782497342308364)) (node (lf 130303739076749) (lf 59930162520133) (lf 3252619) (lf 8781641052375011262484)))) (node (node (node (node (lf 1335431) (lf 792723697592254500) (lf 1335431) (lf 1335431)) (lf 8781505959783715618958) (lf 1108016365720846502) (lf 1135001674567352364)) (node (node (lf 1441934) (lf 1062957271447371844) (lf 1441934) (lf 1441934)) (lf 67623924883483) (lf 974951) (lf 882803944261713956)) (node (lf 103914386186381) (lf 126457260597382) (lf 3260685) (lf 107756703268872)) (node (lf 1384489) (lf 117661972889752) (lf 3342667) (lf 1071933684510752780))) (node (node (node (lf 13221666949) (lf 1062939679261327396) (lf 13221666949) (lf 13221666949)) (lf 12953460905) (lf 13429788191944845590572) (lf 12012830728)) (node (node (lf 10182836929063844724740) (lf 129755660517446) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 7084401006900703232156) (lf 2072701) (lf 891816092325429308)) (node (lf 122606218076311) (lf 1810629) (lf 3293467) (lf 129749620490248)) (node (lf 1417261) (lf 16980353181) (lf 3277149) (lf 8707655914397899292686))) (node (node (node (lf 891803995751956615) (lf 13288128554) (lf 891803995751956615) (lf 891803995751956615)) (lf 93091568007182266614972436) (lf 70926084202605) (lf 891811141905858572)) (node (node (lf 5838725143) (lf 1071986461069115472) (lf 5838725143) (lf 5838725143)) (lf 17114325151) (lf 139104664395965) (lf 655411)) (node (lf 11208532131) (lf 7583965263) (lf 3178801) (lf 8707556834106585333772)) (node (lf 59926672416781) (lf 1056863) (lf 3260781) (lf 9932455956))) (node (node (node (lf 1206988890263601156) (lf 11811815472) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1564839) (lf 2056437) (lf 1153019920293822476)) (node (lf 12416393365) (lf 565315) (lf 1157564759124345024) (lf 15973376110)) (node (lf 8412526037914533249156) (lf 14832804051) (lf 3547567) (lf 1071933684510441484)) (node (lf 34637904994347) (lf 64328208785445) (lf 3375485) (lf 738675006653104154))))))
set_option maxRecDepth 524288 in
private def p16390 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17b22b9c92b0355159e2ee843a8a670c94018853306c1159601285648a2f15ec28b45658a66131a1cfc38d01e20e7a299c5a30a3601e2263c32906c1070e026894c80db070c0368888830709bc23e89110add01b6036834b08da221a0bdc183003605ea24ac13d0505070e0e1806d092a14cc24a88ae870b0e14246449586960d3423688bc86bf09bc2bf857285f713fc24a850083872574036822306be16fc1a582e70386159426382fb082218ec05080830c59131e26384cb11c11596466846b11a114ee2fe853a86bf0d7c278806d08ba15dc4ad835e88f30084069435f8ace2574036856509e221541af888307a604b40a1847886bf0d7c03644799012217417384788b7f16fc458846f118d16fe235846d116915de04a84568acf0d2c1aa88da8acb1594458834f11891596231846d11651586289851b8bfa146a2aec4cb0879154e012894e8a8722b42a94539895a03fc1d04479852e08ba19ac2e704590cc626588ea842715ec2b241c383ba070a036c06d0696084c444425f8bde11f2109c06d06a60d2c10988d2845f0cd4198895e842701b4109834b11b1084e4ac895d00da0d5c1a583330662077417387cb025a084c3e384cb087a176c2ef85fd0bce150c2bb85bf05760ae41de825506de08bc12f87b3017a054a12fc039023202c406a422f86ae0d2c3db42138f96050c09682e703ba0d2c199833112ca10f42ec85db0bbe17ec2fe85e70a72150c2b085770b7e0ae44b083bd05ce0aec24982b906aa0d5c1a5822d045e054c05e82130c8e249c38b4213850e0b340c4824501ea069412f84790ace17e4300855d0ade084c13782970d291f2e1aa83570696258c3e387cb07c6256c3e6496385ce0774199896312ce10f42ed85df0bfa179c2b08577045a0ae40fd829312d3025c00e811692c70b9c0ee834b0666258c4b3c34b12cb132c4654963887a177c2f385770572219c14b880e92c3203414b88628f77007c0be47b78f6e0a5c3dd41c3838621a24afc2b9021624142ba492783120d541ab833506620ae415d8247050e0b340848297015209bc49382128a670d4c46941db852e219a036c1db110901ae2fe8532800301b4000806a8a6b17dc29a48ad8bf61602153c24f054d076e0ed895d117e132c45b48839162132c455486184ca0a0a0edc1db11091f161fa82550301178607b8027014e02fa271c95b09c60f4a2b4c0f1019d139e2788456892b1254273420189760a9a0edc86103b6257c2b487c5040221722b4c2e7066608b42b085fd0bb615a22b8c26501a5076e4af81db0ae222b41ed83471155076e4af81db110515c644285e1025a050c405895f12c20ccc2b48335066217642fd85390ae2042a2f0c95f12c20b9c2f0496183ba22c22f0c95f066617842b485db0bbe17f42f385610aee08b415c81fb0526025c00e81171011178619985690bbe179c2bb82b90ae30a5c42e41db92be1e440ed895f066a0ccc03e85210b8217842b4c43d1161076e0ee81db0f29148e2bd85228a8b179c2a2455f8aa617ec2af44798ae215a4137847904bd257e4ae83e1116d25761a3895892b713c41e9485590c2221c0e3885490c307740e1886092b3088c0504957816204424aac02500f5254e199890092a312a425283ce929f01e428c851b0bf617f429c8513021200240344385870a12ac1d0494d804a01a229ec5e70a79252e1c381250781252623a845689af0e541e744d189a2135c2464901920201ea4a3c25304a2008a480c9010879158e2e08562922700c4489494580de00b403c4943831623e203fc02d00fe240421d49418b82178249fc041061d180e25282d90c0513ee25284fa927b02c401142a5849e0a9249dc0670a4b14942fd85108b3f167c19e49398b06168a49bc5230af616a2152c2d7054924d603d851d00d214562fb85148afb17f42ed425d8afa0972499c27704e6052a498c90f00f524be29385838bfa160a496c9050a31244e03c8309121f148c2bd858a90a716442fb8528851b0a340d944af894612ba414c39507a117b60d5826f121e153212ec24504b916b630085ac8ba7129c41445518bd61542271c4b909c516e62dc85eb0ba5143e28785ed08f920a61f784208afb15f430085668c0712f427d456d8a1e15b413745cf8c06173a40fc3630f0b244c47e44af892a12ba244c48905051dd63c2885303ca1dd23c2c1cb039a1e123b1c8290ec6074c40f492b8b9e180c2a645b583a610a421e45378c0616d2274c4b909f106760af819c89cb161c240c5e70a6d1046274847f09c91036253819507e2107a17ec40d0902104217dc2fd04e60bea204c49708110bd617a82ef050524a61ca831c8bbb17742c2c5f70b090846108826f124f15742fc8570833306641f7841e836f01d40db49258bf6154a284c07b0a3a14242c2830a9247179c2df492185fe0ff4185455985fe0ff401b830a8a17142c2ac491f806e0bfc1858177123b16242a5c5c10a9515562fe85549237245c481c9030aa923fe01788ff00f701bc03d4919885a080c0db491780e2023248ac38f122711f42db89118c0217ba2c6c5fb0b19243e301856c921b154c2fd85189217014404649098a32241e2fd8524920b17ec29c49038bfa149a480c5e10b82148247fc1750a9314742fb854891fb0d8c1c748fb87ce1002175c285055a0baa47cc3e70831) (q (ReplayFast.packedGroup 6 0x20f4426876f1062138c428846913a620f419f85db1061138e41e84e3069a0d3c1a5884b13c3213c4ef883489c70cfc418883d09c6176e195871c89c70cfc41883470ede0d14426883d13c2137441681e70bb611742368461104e213c27183dd1095138e1a3876f067e20c40188345109a137441681e700f6146448384d509c613c4096845703f6086c04787b893c30d144f0884c93a7274c2ed49e1867e20c41a3876f006227844f2c51d0b0a0c241b783c093c7014418b49e193a601ea4efc39501d52776028831493b7098c0664953885206ea2edc03100f6146c2d1851d0b0a0c241b0836f0bb6254a4ecc04d0629275e49c830893ab00c403c49d383a6208a2ccc5510b31064e011894703260a0a4e8c2ff065614224e7c3330b4a0d82490c46d098d13ee1a88361137a245a25cc4b909f515ce28e851b0b0a24842b9830a939b00bc0f2807a88ab11cc22a49cb89e211624d9c9b3098d27260ad818d036d15ce02685130b1e019c0348317051615ca4cdc5150ad115ae02683a31335096e143817104b606ac2a8856a85af0b5c4ab49c787ce03ec2cec1ab0b3a10024e2c04d123200ac17f85130b1e019c18a80f507ba01e42e3851d0b5a1614247830a8b3b16742a74963804e258a4e1c11912ad27063e68510918f01bc0e58157118d26fe283851c937b14b42d449bb8262022a4dcc5170b5126de286826e936b013448cc025123126ce2c885a4936324dc03d49af875215ba2a1c0370a8624824d6c583061126ae0158357064e17cc497c92f061526a60a1895682eb0c2c2c4858b0a96145c0ba89a7801601a24bec1fb12f9247648e8174934b0b34108494f86aa253a4d1c03707fa0c324d0c4290a5d267e0288357011526761cc831c8ad300ac184856900cd266e1d383a500560c9c18a806701b6266a2b4c36f0ad1266e184830b062a0c5c1ba83e712292666214856e932f10a40e381b6932b10a40db4201822a08040884993801e06da4c8c20b0bd1107e1ca841f0641263e2c3858b0902145c060800900cd2636053897a85b312f416c84f89317011c01a89630bce23e216bc2d7022923e601a88f89313019412a819f02f105960ca83f102c9261e1ac852e930b051c0a48282930704744c0c0b1022925fe28d85f492fb04b404b497b826a0ebc084416982d2141248cc91912c515c607f857092f310b40db449580aa015c14143b3828212521d8c3b1076617061be859b8b62166a2dbc4010b8216ba2b9c18b0ae617122d6c363071e0df42d685b692ef17341ea4975875204c4295810892e703fc07e828280fb10a40e981bb121a01f24b8c05d050525be1ad813b011525b61c8836c92d701441ab81311213022c484807892cf1094223843a84030b5c1004965808e019a4aec95d00f1258e07b8066853b0a7414f818292c3120428f495f83ae01ea4aec90f06151a5621681570d29253e216856e9287067c034492b804205f2489c1d7034a244c0e140d7862e214c2f440d181ae00640684927807a05f401080ce85ab0b54100490b921601e248cc56100f1244e2b0895492230ddc2e3488391062552485c51d0a2a019a47ec377018123e61bb8308918f1414462c51900f522f61f7841e916b10042e08598915b14f419e48878a3201e2441c031064e070c0b7830a8bbf05542ef485d8a3601e242ac03901a903ae27883ce81cf039c07580228f9b241c045452b8a7a14ac0454497892e0e2a3e5c157036d11ae261846b08791f1e2f3830a8f6f0c9c18447b3836e156c2cf4695841606da31dc3a30b3d180602c85fd83f6025a0afc15f004517ee1d4810a880f00b403d44038806101c24645f986ee0c322fbc90507520434008852e8beb009403c45f3808e022a2f8c047122d17be02c80968bd70f4c2e6c4bd05b20a9a2e5c0470a32241c48b4577804a15da2e3c06f122501fe037807e8a1300c4284456586961592263c34b098d16fe17f85be8b8b127c4a141b580ea06d20ddc0750375170e24f88f88833127c20c430985fe0c220dec075037906e603a81b88aff01d448c430d85fe0c32185c2ff06150e3e250838e8af7128447e410780e6041a086c0730219042e039810a86270c04189431986020c6218bc301062d04260398108811f01c4047425b848a096a045c07101150c56180831485d70b24175407980de01e203ec06f00f908061278200815b15fc05640158af600522adc57b0ab515062bd85408a5b15ec296456f8bfa15ba2a3c5fd0a8d16ee2e185ba8b63170c2d845c18bd6173212fc60104bd1436300850c8b3b18042e545798b8215e22cbc5f70b2d141e2fb85068b2317dc2c8452f8bf614ba282c5fb0a0911f62fa847c8b3717cc23e45998be211f21f6c5c707d9165e2e283ec867b166c19e45958b320cf22b7c597067914c62ce833c8a5f165419e426f8ade09ba056c5310159143629780ac802b143400a45078a0e0052282c505002917a61ab8071121513a625284e88333129c0cc42a9849e0aa227cc4a509f102e612980b884db09341364421894e1082211c4a70845107e253841e82cb09440b245e78b06144a2efc3f502f9067610a819c8bb712fc1e045d98b8217a20b4c169017d023602880710602144c293858f00ce01a4045808d062a036c16781890aed16fe01881e507fa14222b2c06f0ac915de4a680670516) (ReplayFast.packedGroup 6 0x160c2c6851506120c2c50189d912c6123c2e189fd0b62175247dc8fb0b86173c2e445438a862a0a3c2c3fd12391a961f0886e896b13c428041ff87ba23ba0fec1fd03fe09ba1e5c11b0229014e18b83130896001c02986a5096a0f2c3c2433583ba0cd226ec4dd12952a0e21481cd0f95273e2ac803707fa07642c289cf0acd2a0621285668c2f0ea419e444d885a1132300c12d0c010876010817882bf09a430b4149829208742f74141823a28ac05880d5027a05040af48fd805603dc05388fc8abb07742ae4a5f8646297a53fc3250f250b160f9826902460b1253ec88900da0cf253dc21d0292025a53cc1f3141d02d605a8116915b01cc1d788ad131929de0588119019d1a9e058811b0d4d29560398a54889b080c2264a7582420f02535ca6b14e729bc538c8af064e1cf2537c32b064a1cd2535c059014229ac5298a6d91a60d1c5344a6b86460cac52f4a6987b6232a52fc3dd14bd24ae00c892a94cf0934128818094cb06bc132817a928701144a187ba94c7073c0f08820825704ac4ee812894c320e4467897910c528c625384a900b20c824d8c031052e28c2203c46511d90f3620388f8874300c41cbc9b106c103f61e683a081df01540a38397015e03f4077497982ae25e252fc9290e8929761aa89d894b7086c2734a598e46073c3944a57907a072c433434d869a29561d7852e88f309a423c817b01e2067c0004a419482203a529c3230e7a0c9c4b888ae930f09040bd47418e421cec3a083a3874610b44c34a5181ee258c00480be947706bc51d4a4f875e04d40854a4d84a6093c08a4a4b869e1ff2524c32b007a05ec0c0819f00421a9c06a80f106de00042f38a0891cf0f741f288e6948f0c943e64a45868a1bbc1f086de9487050c1188096948302c408d803d04d2035251fc077014128f61918928947709840bd49dd8162045a358c4650a7d1a8635086b1039628da4a7c26902f5247601b891c918f00bc46347c786561f1a488c075129d091601382448bf30d5c4ee433980260ce222ac21b08a9165e17f891086070c0c2cb43ed86060fb2056c24b01591436125850c806b00d42fc49e386ae278a2b3c567061528e60a482dd012d28de1238249146b10b40dd4a3385fe26fa49cc93906c128c6216807b121a06ea49cc939061528be1238249039e06ea072c0e5029d276e07f89da937f092c1248031137e2752507c03d141d16a617f85c6802b0d4417f807104960924023832b00560d8400a85a8848b092c1228a2d81ee02fa515c11d12ad28a602689ee944f0d2c1948a02880f243c2034861864a15620afc15f10c117fe023896e8ad304742b444cd8a1e17fc2664a25823226a2511c059134928861a7846106c1181607b8604923b247418549dd864e2772207c113022e02c4095440b8746261a0afc05d02bd0f2620783410815037e1e480de943f07940e988208bb70d442ed85f4821b249448281b9036a0cec007810c8a9301ec2a48176943b0fd44a442f985a60be22b6c54d009e15b250dc1d300f50a2611582890459257e0ab857e89ab00bc4af44cf89aa133a50cc4df0919285e1cc841d0505133e267848c8a7f0134194853f098d17de14b81ba826f01cc14b842d0bed013e0278137011527064e080668f77005c3dd4a15803e103418f4a1186a2011c1b0853f937201a2165c2cb04210ce619b80110672284414b853f1427142c0dd4a11852e0432507c26902f1283608d89a8938b0d2c4e24139827217ca505c05908360c7a502c35714090e7e28e85150a321634026835500ce0e7c18a453d869e0d8219ec0730852074414b833d0a6214f4285810d001e254a504c02b06560c22503c031061128162c6890700a22774045838d0865280e0268316934b0cb4494428d82fa06040c8828c925b24b403c497180b224a226dc4db088124de4d281ba81bf037c2bd405b80b625c2016c02d00f224dc3e64a018286045a4ffc04d064e019a23cc03d08f206024fec36306f9149602383510be614944f749fb80b20c724fcc34f08ce0d824fbc03d01a627d6010817e93e70d5c4ee461983c201ea30bc12501a1185630b8615055a18624f8c1e713e1215e4f9887303ce215a4f9c1d3039e223a4f8c1cf03c220923e3c02b0f8e27be195802b00cd27b6018807a93d70d4448b493b86a2011c49d89168d97193419586ca90ab0934129885493cf00ac014869e93c313741e049d38b420d824aec3fd0f1d2526018895c9263129c252845a909b1dbc1fe87aa90630d441b0482d92720d82413c03506112006018893106111f361a583608d57129c25284528d53011c03446a7807a0332284c2ff0a11085e10b8831067e274c41e46a5884a0d3c29745db808e1f3428c44e389e2252210bc217107910ce09683d0877f0ea4084421788661f6c1f083dd07ca21144258851068e1dbc4a2851b0b46085c1df834f069627821dfc5db06c1085e1a2884d09c60efc35586a708ba1184236884f104e256c27880eb01da13fc22b821705e910ce2ed8433069620d41a7884f069a212c1f289df10a110ce21985a30a3627543b7834713a510ce4f380bb05fe1aa435283e106c221141a28347024a0474426876f105a200403785c713aa079c2918509091e0fdc21983b10b3d27a61d1834d0add266603a899893cf138c4e9c3e11089138e1a28347067e))) (q (q (ReplayFast.packedGroup 6 0x1316262883081df2094077828291fb00c447e454f80de013436a89190761095e0378359081614bc2b183ab04be143c2a785ab06fa03dc48c8a510002012c12b81aa930309944c08282817b03dc52880bd02a5209613280ff1049260627b845692db0a5c4a9800f020d253e25e85f4923b2884262c97f0b450aee26282e90575172e0188351123a172c03d48c587462312272c46109c9193e0f48a3a85370ff414d44df87fa085a18ec4d309be12341bf839306da007418e464d8c9e19341414439884a117c21c492f808e2702252c4a508b1006e010801b01a90f3638983cd0e7115ce01885729203117c21284c5120115ce1ab8572925b25542b0896481b303644aa450183d2253a251c4a3094a1402491c351072d13fe0e9886681b30d7402385190a3a241c28a808b122e036403344f38a0613fc25684f300b60c7450b831e817b02f41568067001601f221ec42508c210f221dc42508c210ea227c4eb089d24864eb8360923b011c018835109f617c421b892e922b0dbc4d640d981b20b3c1068576897b00c425e48fd86a615ca086c297021a2312227c413089d127624e849f08951a9e13486a6905b1184540482580620c2c50383f515111fde230834f10591bf6230834f072d1bd614b810c8ddf04744d446d9833e09540bd45af824a27821d8c3a9076115460fd8a82845b16bc07d8551035502be057822c8bbb17743f746d7864e070a352c295030515c601e85708bfb0d4c52a45dd915e26d439e45c1875a143a2bac92d12f5159e1fe883c8ac710ac1d6852e89cb0d3c1d044bd869615ca1dec03110b907160eb81c510490cf61a5806f0a650b461ac8a5483fb01d44d041db809a00ac03489d9062e28a406d81fc80db29ac03681db014108be01580f704b208bc48f41db83b621fa14dc30b0bba10fa055c97b149e0a6c05585c083b7076c53642c594d2234a117c00f017d076e0ed822f144a203a117c73d068e08ba15cc2ff0b1a15ac297422f919607762bf87ee83b71cf446c81db0d4a20f20edc73d11b20d1c27286d7045e16242c085870b1615e448289230a2e0b1444481dd05ce132c0ed82b8858b0ea408181f3024609a42b3836f077a12fc16282c705260b4408582a9025a12f41e9422f875200ac17f85631112077417384cb0db20164433833d052e0ae41178575025a17f408646d98056158c1d482ff14fa219a36bc3471195139627287ee8dab10941aa852e8d6b10941aa856e89cb139446546a5805615641fe81d9034a162c48e8517134d16c61ba8371122915fe01580f711f20ddc4c7456784d2048c01d80d101aa03c40108001033e29e22b1c30b06120fd41b7898089cb23e427288fc8703019c03480f1033e27da0d4c3810351057e1c3815e8a7300f40a0406d94d601b405044b3905a1562036c06d068e11ae1f088808663105c4e3428d883a0c82116c0b1029906a6059896c80db27240368a310dfa0d1c0d4892107c21b620d4ca3107c21b640d486b480db01b41a38a8707c20a2442241fd8af616e42e241a98056168c2c1830b07ee282424785a50a2a169c2ec856308da0d2c11685b080db2724545806d068e1a940d489f907c223aa0d4c46d005610a40e3856707ee0fec2d185a70b4a158c2ec851503520d3c11641a988da00ac21481c70ace0fd42d1858314120dbc1fd83f70b4e158c2ec85a50a2a06a40fe89810afa2a34198889083fb160c504846d0afa2a34214807505fe292c116856f07761fda0d4c5a30b062824236857d151a169428a8555005610a40e3856707ee0fec1f080f712c60dcc000800b009206a44cb89530afe091c25986f504be07f20a4c0f7028f00040cf817b04aa2942036ca8b13920d1c036892107ba0f841f288b711ca277c476406d868e051c35285a30b0628241b7857d068e110c236803b05fe01d421481c7151a01b402c8947051a052414889e909962232148c3dd11c9052602c839502920c8420e829108d6132c07588928523222c3fa84c501de23b429c828280db11b42d1857d151a10a403a802b0b060c2c1fb8a09091e0bfc0368a910ade0eec25883650b621b5436b85c0828f00ec0f986a50b4a145401585a30b060c2c1fa8a0906de11e417f80750852051c14687f513d21fe2146c46d0b4615f454681c70056160c18583f71412123c2d285150aaa0f8407b896306e61bcc377800100160124547414788da168c2be8a8d097e071c015858306160fd453385a50a2a250c504836f08f21554549839502920c8420e828d02aa265c4a981fb052617bc0a3828304c205ec14882c0952711b42d1857d151a10a403a85831412110c17f8a9115260eec2b7834b0fd12a4e2d887e6952311b42d1857d151a071c015858306160fdc504848f0b4a14542aa83e101ee258c1b985b10daa000400580490dae2a3e0d4899712a607f4259825e8b630d2c02685b0951b10a40e3843c874701d41d14a8b868e2a1a544c36f13ed2a1e1f088e893df0a5c31449cf80b20e54190459b8b3627f24e4c3e11391260601d81f3130127261a387429303048c134844d81aa00840c042c982322602144c46d139d08b62128583141215542be846d05fe01d40e38203146e265c0dc844d0ade10f4144822d1392002c25982c9093e0d944f7825f01ea09ba542c9630ea516c601584c70a7e168c2d085a50346) (ReplayFast.packedGroup 6 0x26d43f743cd8e0e1c840e58a710799130644e83bb0e7a0c9c02683450f3a24643f844b5852628021ddc89d07761c6c193805701321daa244c0b1079512060ab84251282152c285843f02ee0acc27243ed852e13921ddc89d090202641aa83bb064e015c2ac85810b1a122450143bb87fa00dc05d84250602191c383864500de079403d85210a3214744a086d50b0a10fc4d184bf07761ce41f6894b1111122624485590b12250402b83fd12ce12d21f6c1e500de0ff401b8425060201ec29085190a3a148c4a086d50b0a10fc4d184c109920d941be85ab0a1e10540acc15907d91206240889c8873130c21c4481907a0264188857309020c9c02685590bce258a2b9c7510e2615a6193805689031c1c5388056845f15642c3848107fa078c117454f839621aa2a4c02f0c3113fe0f284fe8a7b00cc280c259017d13fe0e6877689cb055c51a44db84b21522269c1d112d912f63fb8558896b150c3bd4489839a1dea23cc3e10f4511963bd81c9111111362c2830c889729fc3cd44458b4e17642254107814e041a21ac4d3143108ee50f823a87d70f84473437f87c623221b6c485091109d61348274867709a45244275807a09d20ddc1070216003c19d81ba869b011c4b142cf86fe0db213ac30b06120fd41b7844c832f298c44441938326065c141422184ea08820c3c16b030d088613982208597055c4d841db8f9a0d2c51381db088a0ae215dc1f109b504be018807b0a3a161418585190b1a241c400812f1245061e0c383eb0b39095e09883be825f04bc06f423b907e072c43442399072072c43141b788ca14f206fc9e313e6267c2f4818d0b8616e406f41478236255a016c86710ea1f7c42f8461005904be2f4844713c503be0a189dc81b302c42b440bd8b3206aa02bc0bd0e7a02f411180310dc61b7c2df80ef0a1201ec1fa851d0a3e145429a854501b21f2443382390852236c0a3821b00ae17743f785ef01ee2464528812d0002054c024804b050e0b2a02bc0d90f9208e446d821b006216fc28483f5107a01ec28e851510ce10a40a38519120a1484285880106de1b7c37286e30dc2088c0db8889025e203c11d85ef012e22bc022805700aa250c47e8381047a2604469423b8162236c2df883d0dca1b84111814311a623f42b888af033a0eca097c96d052e0b3c09789530016056c2bb4239806216fc28483f500f6147428a853510ce1b7c3718223084a051c104820704721fbc07b891914a2000402482870bd908e601885bf0a120fd441e807b0a3a145429a80d90f92219c212814703f6161428c880106de0fdc1fd86df0dc6088c03782ff036e222411c880f047617bc51588af11960d5415c423b8dbe1b8c0a1825711a508e603d8519120a148428586df0dc625b42a7812d0bde22ba0dbc1e908f1051e03d851d0a2a1484285883d0dbe1b8c11181b9036e002c0ad8919129a019c3f7819f01ea14042bb82951111050636c800081b300c403d851d0a2a146448385210af220041b7850907ea16fc41e86df0dc6088c02380d9125a15cc48c896f129a236c07888af0fde234c0cf89f7072a140412a8889057603ac46e40ef89fe02f605e80ef00621bf403d87490a320f941ee874b0e8a11d427881410e1a086c22b414187ba1d141f2874b01d628141ca873481df074c39140bd844600c41a684e5100201ec29085190a3a147c25e850b120a145429a8545086a03bc2e583e507ba1a040a381e9047204b40a0823b096a02f436144b59126138c446423b8d6e21dc438868b08ea08ec25684b48283088c272803100f612f41f283dd086a051c11c851d0b0a050434442398bde230c4ad88ba828310d401e81e9006201ec1ee851d0b0a146448285210a16088c27284bd10020dbc096823912da0f8434188bb0df21bdc40b814111c91a0e096896d02861a5c34181af104908e60f486c1111a08e435c468990be1adc2f7868b047308e44124147806201ec1ee84350a3a145428c89050a42142c11184e5097a20041b789d107ea250c0a38097025a1a2434c87df0fc21b0e3fc896d02861f5234cc12d007a2994533868b0d06223445d86f912da06741d988168d0704b40a186b912da1a64341880a8d73221436186828d17217c35c868310e11a2632784790d121a2c3f487f90d0706744c24681806201ec1ee84350a3a145428c89050a42142c11184e5097a20041b789d107ea21d446088f10bde050c096881b12da22440f48479028e1ff20cec059035a10740ce45cb80ee026a077c34d086a00c403d851d0b0a148428589d107ea13942df81fb0b961a0410a821b043221d437f8701085206dc1ee800b11e2246449a87fd033e03ba340c07b0a3a1454290850b04461ef43408683085206e40db800b02b6246449a80670f6a067c07a85010aee0a543e0443589ca16fc42783e507ba2144425847509e210d422b44c582a217ca21ac5bf03f6086c2e587b8869b074c411891d037e074c0a384c50f7a088c41887df08860d344a785ef10bd051e01880f7128a252428e83f50a2a14d40a3434d83a613143de89490862215c13481d30d721adc0df806f05fe0fd421a864f0a0229240d6811b130a17d44028871069a1462262c1d30862011c26283e1123210dc43788570fbe057e0af80f10f8d24760fd85cb0f7a086c418c91d10e9208e0e985bf1045)) (q (ReplayFast.packedGroup 6 0x17d2034c09900d102ae137883880d3007c05580d900d2065c1f085070af2073c4154197832e0f843c3419787c20c9c05d835506021db43348667032e1d6c1ee87a1028617ac4ee4197839210b403a802b072101a62168075064e01341aa830100d2065c4aa89bf0a3214742c6852f0a2a1614501849f0ad608e441c406980d21daa06cc0ab01b211e41f08579039e222a06cc167085a01d4193804d003e02ec1aa83010f36015c4df85c713aa252428c851d091e163428a85851406297424f841505721652055c02b064e0ed4055849d003e02ac06c8345076a02ec20187890eca073421c4403876a10b403a802b064e02ec1aa830108061dc433986770392161c3af8391852e13942ab850b0b0a14c45048391061503661da802b064e036424ec85d138903661a280bb076a013419380d90f5601d401583270602288420185a30cae19643aa85830d6a282424e830a81b300f41a285871442168c2d285830a2a03622c3c6ef07ba1ea2201c1d1087102ae1da842d00ea00ac193804d003e02ec1aa8301080602ac4df85c713aa252428c851d091e16342978515140629741b28067093e10544fe80f50b5617042d640ab860a007c3b583bb0155100e2018167076a0c9c00f80bb06aa0c042c385c713aa252428c848f0b1a280c52e84150b2b16dc4fe4587868a1e722bcc02b064e01ec28d89c489df0c14137449d87f60fdc1d84439885a01d4015832706aa0c04230882d14420fec1fb85a30b4e16842be85550b061ad42ec858d087a28dc504849d14ba12c41b2859a88070c9c02b879a87230ffc1fc83b0859f0c94398428784de20ba00fc099003d00b61888a711139007e016801f0f3505a605b82ce817b0a1c05e401f805a007c39e40658286025a00fc02d0622007c53885dc803f00b400f8041867e227200fc02d0fde0094026806f005a05a41808579084a03dc48c89450646227437286e11196148428c851d12821b5420585150a6a0ea44698065101e067c0a1801f07ea10e446e83d107a60e442778402803f010449f836f018e095400f4579805a22741a088d8889b113428e455b8a321474202c58d0a5e14542c2856a803f05ec0bf801f148500b601684050e120c94026875307c2258c3d185150b4a2884286c3450f550eb61d6838e80a71634230842506aa0c0402944d982860f42202c02d064a156c2868345096d00b60b4802d0e121e3c3a98329009a258c28a85a507c228840db87a30f561ebc26c81ed080a11dc220402d805a1304398450d896a1f342d1851b128a1c5225ac4610e8d00b61888443065226d401287e3096a0d043fd81d3005905a60b4850d0af21f6438d83630ed515e63b7871d0ab70f84192897f138914360b4830504de05a42ad850d064a15ce25e87aa8ab705a4283850f87c20c9402b8747068a1d0a283c3e100de0c9401b8301009a26d44e2851b0b0601ec4418a09061614441ff816d0b1a141452e83dd099303742d6416982d220f438e876f065226d43ed4169899205a401485070ab6143c2ad8329009a073451085a50a2a258c3a7455b8652072c4da87de8a0f12d4283850f8f5614361f083450f45141e25a8329009a28842d28515150912d619483e1136a1bf43fa83450ff505a60b4879a88cb08cc04b41698fde1194264833f00de00a4026830101ee232c2fa85210a32147428585150a6a01940b480a3014e203c4338a570746139425a88d289931194260873c89870f743a244c1867e12de1f0874288cb119438c882f0fae0fb43b344658e6209bc3c78329136a1f8a1f6c32913690f36194889c86c70c9c4da426f813204aa09bc1c907d904ae44e83bb079a0d8c26084b70f3501a6444879701760d54180877b08ca01d4216812b0a22160403483a9052e167c2ad84e480d319943318327006e0c241b8830b07f20ffc0ab842d00ea01341aa830100ce01a407d80f5034204dc2ab859509ca0e9c3524137864e0c241b8842d00ea01341aa83010b22141c2b5850d0f660824137412b8ef61194444879706aa0c0449283a3026e13943cc87590526050c09589a8896f130c215ca4500de0134193803706aa0c0425b85f50a3214744a485c70b1a14542c283f914062974033849f085512de52282398dba01bc0268327006e0d54180844310c608e42168157100201ec29085190a3a142c2c6852f0a0a14542c28a6109ca280c52e836501ba019c1858209040e12dc20a80fb07fe060a261c06f009a0c9c01b835506021b9c37488cd0bea25242e385190a3a0fe42c685150b0a2974033842b857203d421583db0b61130601b87070e721304390806f06aa0c0421681cb00f6148428c850b0a5e13941d4829309121c5a260c7070e7222242a485210a32142c0f0806f0602110c39087410596139438b829301dd0d8e1e6889d07761cf41a2804d006e1e74056c06f06aa0c0411d886900f610b40ab85210a32142c282852f09ca04141498983102102ae1da80bb015a22241da80bb0f360134193803706aa0c040378a450b8e27544a485190a3a0ffc1fc89050b1a14545018a5d00ce01a424f80aa815b22240268327006e0c0437386e90f3a152403785190a3a171c4a489050b1a14541ff83f914ba019c03480ab86c627f407a816b0b6616b428280ab01590f3644e831109820f3419384c30ea215fc3cb44c3864e) (ReplayFast.packedGroup 6 0x2b63d381590b42168c2c1857d084a0e1c056815f023a1d5a0afc42505fe0b443ae40ad9462260c1278539030a057c218832b005602b20c2c43b12ba137c3b3416f888602bc261814902d30f74451415f89fe1d9a0acc3dd14420cac3c641498656015a016c01f115e00b439e40af807e0164057412b8a32275205ec059146206b40d780bc823b2414168801112f5041605882a3079500b6016879a817b26142324053846217ba016c059005a26940298928805b01640038443005a00fc057c389065a0c3c18f8a15117a0664011827f015e17ba016c007005a009403c851900de109446588d3113a0bfc205402d804a00b403c40538646015c44e402d8a42250428c8425005a203c469889d05fe0b42016c387146204744c183c1049e12fc29c889d042e159c0f2843e800f014c00f8007005a02961f0833f116d01fe11b85ee80a7001c016805907c20f744d2833f11c900b600f88af005a016400389a5058900b619f8007803e00b400380530e061c44395894500b2146c2d183dd144228f439740538e6a01643848a5f00ad001e00387e3000e007c44b8007005a11841a7878f128a146c2d1836107ba0c8c4b888a2800f00b4230834f084a10c411182ff065600ac02b857306c21d4c338876f0b46169407b85830a2a019c504830b000e0dec1b983f507ee15bc230834f06c2169428a85a300d615f40298149096206fc21e405392c6012c07b800114a2091405e402d803e00b40298043113a1cf43cd802b0ace0bfc02c8425088601bc02b80a50646294c1da8a15063e1fbc36f86e3107a234c011841301ee25140f283590146148428c851d0a4601fc2cf89410ac614d40ac845f075610fc09580c106f61332016c89514e200b2029c73d0f36014c44e80a580ae294c162407d87b6234a029c89d00b2109417f80570646294c4fd831f0fde1b84469839901ee0d64456880f00a622240f4812110ce074c3038101020a0fbc327405380ae294c46980f7128a1464037842505fe0d64297851f0a8a057c17083ab115a203c28e85350ac614844a0805906460c7c20989fb07321b8437186df004a079c48088dd05ca0b8c0b4800f014a014c18380c7055a01f443340538b0a0164518807f061a10fc181845d06f612fc23e850306be12b40c2805282d3030405f8307056e10fa0afc3c702a504ae01280f703ce0ff429e800f09b5041619189fb1462181c1cd831d078102ae1c9816880a70ecc1418219012d00b63c880571129007e04c801f005a1304029406986821d1a00fc01f005a12dc029401f805a014c167801f01561c0c38c806903961c7a055c2cf0e12015c1a28746803f014c016870900d21cc400f81bf005a02ac0828729024a138413483bd058e168c17981b70e9504161558a58815701bc1aa84b50a6501a61aa873100620e5c1a284b480a71cf4016c099005a014c055834107c20cfc03488e881b30f943d740ab80a600b419f847880a700b4029801f06220cbc3c783e111420e1c0128329073e17d2034c4610ac900b64338053005a01061a0889c805b014c00f802d00820a1c3cd823b11b200942168075009a0d541808a1b0a421464285852f067e01a41d183a911a62834407406980ea20e40ab84e50a0a0a4c051810507962032020c79b00822364012842d00ea0d541808a1b0a3214bc03488cb07120ea4520406991320e8c1d4889b141a201a016c053003e222401682870f36236411180bb039e2554290850b0d4201a41918025007e20f424083f5015501a60e789550a3a145428c858d0a42142c0128075009a0d54180806914ba0c5c0e1806702ae25e427284a1082e069c07a850504120a5c1b489b6805b2224029801f0446059c020879b039e01a44aa8521128223642168323039e00f446584cb087e0fd401680ab87120c3a034c42d009a0d5401281cf12aa148428c851d0a16163428a8a2f1406019c24f841701ea15dc10482950371014e04c802b064e01a405580530ef902b6426830a81570f8424e406980560c9c182804d06aa0c0411180690256015c2e389d51292146428e848f0b1a1454501894d00ce105c20a80fb09de1672034c05300560c9c02683550602088c0b3806908621dec2e389d51292146428e848f0b1a1454501894d0662019a034c053064e1dec02b886880a70264034801f015602b4029834507c21e8c283884480a702b4193805301b20f842838057108d036619383e10eda12f43d24053815a00ac1938223076a127419380530b0a16940db8a2109ba1ec2029c3b500560c9c05d8a0906160dbc06c80530ee205bc35885af0f61014e247842d00ea00ac1938355060207342308a2107ee1954329853f0b46169c2d085a50ade176428a836500a628a41be841704590366504832700560c2c24783b5085a01d405d8355060210e43b886730cee055c2c383f90ebe0ec448887b30b1e168c513844706c102b61f080d9015a1e8a06cc327009a27142c18196815b07a4026812506760fd40af40ab80d210b403a8327060a007c1aa8301039204ac0568057015603642fa8a450856146428e86a3080902b600f806903920d14056412b82561daa056c02b064e0c14026801f0472015c056883e84730eec3ce41c9864e01343cd85f5121e065e134802b06160c241fa836f070215844ea40d986021e7437386e90ab6)))) (q (q (q (ReplayFast.packedGroup 6 0xcee4d5815104f50ce61a4847886630f94476431f87c2228218ec165004507261858309091e0dc40e4407380e626ba187c4c90a090b76236839684bf26444de8a2084970acc43042498a5617ea108c3390c2d080e25384a4815f163c057859281a30d2c1948301098e034449c89210a7e168c2d085a507ce0fec2e289990b1a14542e885d506ca2764186825f0b76036c1d641c1930a071a0d1c157039a10a449b8a828253068c094410186960ca45238939124203442d085a5091e0f9c0c5858d0a2a100447d8a5d061a172406d830e818f04040638a0e8123080c0d281c101210646124824b0a0904ce16e845109d1031e0c885d2818704c409982108007031c00180c2833701441ab8975000625aa0cac1950336008a06ac0d5073a033218dc34b140a274a116c02b0459025604a817c861f14dc2bd41e1877214ba019c03303c10936193824c861b00ac4ff40e380620c2a05cc0e301710c0e01c8a76812b08cc04a408d804a023217cc4a309e5035e1ab80d685ef02242e541e183c2136a0e9c1d312d90bce0138a2c8597073c16542eb85be13a2173c53b0aaa134a172c29703750b8e233839685c3172c3d7427f8a4e09fc294422b8b02162c4838517045509e623682790a7d0b5e1ed88a284e713f4257827309d1079e0f3894485a724cc17c41c7892a025a0e2c1c5038e1eaa0fac4a9094e0c6a080c1f5020105d6195802b02e90b46194891283b70cac1eb858d03b50ace1928a050b0102ce059803d024a09a41c180d484df017420e831e825327e447d8a268123024413740d388e2139a067c0cf01a609a409442a3884a0d742cf428783a2055c1fe84290ab20a1c48f858905660a8a167c02500f6158436b42c586562842040c0810dc108b6195822c84f7011c3e341d99082153c3cf41c784f607640e342bb83a621ba116c35104590ae6036887c838f071c3b042b788961e3a0e2c1c504f50ad61a480a0851f0cac1d0428d8112027a0a6c06d013d04360e7810c81930b4c0a640b9851e032405c426d80ba0a320fcca7303f20f3444b414b822a052a05cc26d090602e20fcca730e61063e23088ea812b063c04a81f88117241c219808a855314b42ff42a38852284a0fbc3fd03ed0a7617f83a2853712640c04289864a015a143c03705350a164ee81470bd509fe2c1899a84fb073434a41f783ca07da13dc7750ec509e60d2821684e30c042fe426f8382257a12ec0b105ad094e23b82ba811b0d5c0464247848e0a72128c0730aa509361f089c4848b050c4ad40df920e163406f40d780a213c422b845303f6104c06b423b86021b52097c325025d08e61f08578845b0d844dc89648457011c045815112c907160ef81c4844f12ec154421f90a627ca104c2dd09f107e616d821e83ef00c4226807a83cf1464483896e83930fa445a41c38112026a04ec06d013906de1118a3e8367007c41a41b1920606f20cbc42508c615720c2c14307a505e61f1885082df0264036415f832a0fc421041598262267a087c615021e18941578626821f0ad41588628820300f4134818081d30dac07480b881a326cc51340ad80b20c7a049c38701a102462af822a810302b4040895881070c94144408181220d0c056822304f209c4127809f021e020c52680810c7a190c03681f905ee19040c28100810302b41a180910446027c0878083149a05bc0df827104f606c413c81a5010207e417b810101261a3c17381588203088c13c827105ee1ab4173815e810302b41a180910446027c0878083010229340b781a513ce0934129806d0d9a04042368855019a14fc1cd86c5073a27ea049c0ad06860244111809f021e020c0408a4d02de06944f3827104f606c413c825104a60bdc0bc802300b2024c30686110d7e089c29f4179849e0a5c307416f844609e4138824f0d3e1a3403681f905ee1a740c2869a821f02b4111809f0692043a080c27d04e2040413d822303621a7c3218685034a1812087c27104f602b4111809103620d0c128827d04a601b4366869f0c8611b40ec81a5005214fc3628059004600e4080868501ee1822048c343015a088c13d827104a2093401d8179128e027c048816f044609e413882f7049e094c0fb808300da1abc08786bd0d22061617389ee82f300ec056822304f609c4128824d03e605be0d9817882bf1a6c0ea822304f609c40d8863f034a056631b80830c2102b605685cb02de0d1c33740af8a36160c28b8882815b1aec1ee815902be1bdc51180af015a0ca436d40af830a02bc01f8947008a19bc01f824d04a600941c480d301e2242a057c6db030a007c02681970cd6194433d89630436144428a858d0b4a02bc51384c708d2104c22e89cb0cfd065e4da83e1067e1a1a0c2c3e1067e192a0afc15907ba1aec0af86430d92196c2fa85190b1a061436286c900b2122c13d83e50da20e54075841e830b190c00f834b009a0ca418a86cf071a0f9407586d082bf05bc337815f068a1bea0b7c3e10de1057e365805682b3026435d40af8cbe19d400f8a270cf6104c22a40ad84f609e4138827d0c99029614282ad04ba0baa016c1cf1189001e00f802d000e1e4c05280ad0292225a056c72b14de015a003c007005a01642308425069e24a41ca832306420f3c1b0841309d61112003c02d000e110c0b780af0e121e9c05683db0f45) (ReplayFast.packedGroup 6 0x21fc3e4889d08aa1cf419781f90826013443380af1112073c4ea85a912920b3c29085190a3a0dd4285858d0a2a280c18c830d06660d4c1c6828b11a6037c0c385f7101d02be01487c910fe0c4422a815f10ce1cf4026841304361b8c36f8443060207c40638217015e055c0e589d514060c641678639118e148419981a1034e0374285893681a310c40378029062222743f781f90b2d023621881b700df019c01488d880d322740ee873c80cf0d243cd802980d201bc0468029067e07541f0806900de0094097806707c20aec034408d811a17d2033c3e100ce00a419f88e880df12dc19f802880cf0d04014c0ef01a201a40698029004a286c42d402980d203bc069824b004a0134194806f0052059c1a583010a32147428d858d0a2a168c4ec8a03129a019c510828b0316036c0d5854d0b9e14dc20c847b084e0acc1c7408d80d20094026832900de00a40b3834b0602146428e851b120e16340c885150b4617a409c894d06c2089404640d381a2072445240d180d2034c14480d081a701a417b80e101de088c06940e180d205441a280ef0052059c0b781d701c103be398806905ee01a4192834b039203bc0edc0570e8d03be01880ef043d07261a2815182a202242e5806882a30c7c0a884b704460c94034805701a701a4014816701a627520a8c151063d03be0ef80ee82a301a4068806913aa00a40b3815103b61d0a0a8c1510392087e036870e839301a4192806f06020d2c4ea85190b520edc297803102a2163409c851d0b0a00a40b38a45039210bc39141db83ae076a0f0c193038d076e07080d283af01a44ea851d0a2a0cf4192802902ce01344a6822901a505461a5832500d2275428c858d0272146c2d1851d0b0a14544a485a900de013451981da8037102400d4129832a108a068c43100da172a041c1e9049901a60418069025203440a881d706d1020e19f808280d305443a6806902a2075400f87ac83ab054405040d184be01a6041833f043e054418882b70472034403481d502a2078418d80d083ab05441f287b081a3054418882b7025205440ea874d02a2086c068845d08d2139c3d740d186960d842d0858d0272110c0a8866d0f1e1df4068870883ab05443a6823902a20752094c23902510936507812504d2006a11cc3450105087e0a880d683c311a43d741d786220ada0eac06d0f1d071600c89f482e70e9c1ac416d83aa05ca034c95b01d604b41c6821f133d00a6034802881a70c941a585190a3a163428a858514061b5c5148a0701c6062c14583e7091e1672034c21701a60c94018806f06960c041f08069009a08e4057824d07da0c5428d858307ba281c071888307fe05b4187851080d301a428780d3842e034c18f81c503ca0f8411d41c581a60bdc034802f07c204be03d851b0b4614642c6834b0e861f3c19483611406007c1ee845d082623ac1f288e50436116427888ec81a70bdc034833f06220d2c3e1801f03f2229c06983451149034e01781e5139a0e5c29083e507ba117428588a903c2228a034c15101a61e0c10b806901a60f841a2888080d301a419285bf01a60c140a8816f038a04ba069c0d3005104a60a887aa81c327b428d85a30a3a145428c858d064a2004284848f069600c40ef81290dad034e03482b905a2085c1a583250062077c26a81d70a4214644008397025e1424285858d08ba11bc1fc83ff06ce29141f083dd11d61f3c37988ed11ca13c4069824508a607ec40a886f0826055c0da831706260a7c070881e85a3085c1a58069064a00c40ef81d7025e0d141b342b9869601a4192803105c6075c10b42b3878a14ba12fc1510f5901a60148069042e21ec168873083c30d14452885b0aa2139a034c029067e11ac0f0821705a201a20f0c217069611b426a85211282146416883010e861c8c037842903c216d2125c34b065200940efc1df05b905be15c87be82a30d1c03b808281df1c2c036872481bf2834077814312ed020e1f0808301be1e8a080c1470b99037e1f0810102de0d0c45083dd11ca1d0c192844300560acc19d8a0907f6037c0a840d1805603420a8c51102a105be1a1810108621f3c0b788a08107020c125847906860d941f088a111d60c9412f886e86cb0f843e7427984ba0a0a125c10108f108ee1a088e882030f84048c34911d1020e04183e10521020e01484790686020c21883e111d608ec450408381060d241a188a481070f0c0b383e10e8623ac080801f08ce2202014c02904f20244041833f0f1d035e1ee87a6810714341f283dd0f5e1e9c10b824b0106035c3a6878308ba296a0a8c3dd064a0d944b2815101ea267c2d6821e86d3097c3be409184f2070c13c82170e9a1eb4384801f0efa02443c1436780da1f4a080c02b020214fa1b2c051064a258c07b85130a221f1c2c180df104d0ce6111814c84f30d1c014423b803e01b2048c467012100a61f0833900521e8a101c3db11dd035e1a58325096500a61f08028809f01d40c881a28053085c4748743065200a43e7804f07ba131c51083e511ca117447580d711d900a63a188e9042e00a413c80991101063610d82028273127c2508312809f0ca402883dd005201c41a583010b421694483858d032214542f4804f0272289c4ec86a9093e06340d3835f0bae16f41c7847b06ce08ec20c4359885e15ba1aac5910bf1)) (q (ReplayFast.packedGroup 6 0x438640438052000400a80230092010a027c049009d01761a3805b896e0006024833900010146111816e809f088c04e4049868a12dc00082230569008e00084c3002a000409d8023068a026c02c8a3d0091012e494805d002e00740fa848902360a844ed805a8093076c38440438e0a1cdc5398056807b0f6c3a24023800212da00ac727000300541a3800101410056235800180a2026400a8345027600040ff83dd02921e9a000c13b0052000445f802902921e4a000c05102760124011804f06560e5441484d9025a25244ea85190a3a147c48285150a6a15143fd8819123203dc08380a7009600040a982f3055a03ba011c04900a2020402180bd1462005409d86ef009e008c4e7838709ae0e54414808305be223c4ea85210a32142c01e821b033a106c045403d90f2073c09b40238dde00f402c802b0656110c1c384d71052273c2068083004625244ea83f502fe02e406580fd04e62792027c7ab0093014409d8149000e1eb426b84f101b1010e014805102760cac030804300921fac3ca88371232251407b80090a3a252428a85350121010e09d830500c2010c0288059009e1eac04989cf02ca008c47a821b0bde050c07480eb07ca23da049c0590656110c4e7840d0046028c4a489d50a3a145429a82170ff603dc048c09105e5013e09d805100c20164182804301120524003804f043617bc4e7814302ca008c07480eb01b102460b8800080c300a4028813b00c222fc024c029011200ac19582ff0292001c3b486610cba01243bc4061802a014409d80811462016404881250126035c03088f481af110c26b882909ba0bac4a54093802a020409d80510122049402c8a3101120524003804f00c3086c53d89cf083a070413189730125013e015832b05fe1dfc33e87730cf201260e681570ab201243c285890b0203d407d80610342142c027409180b228c43778091111e1eac4f889ed0a421464285810101ae04de4828879103a1bd4300812a820321cc10b82cb1031024602c8a3106560524003809101af086c53d89cf083610740e084d7072a13d40ea40918efe1e2c1438772811713d40ea81c080a300541a385cb01ae172c028850d0029012619583fd0ab207342a187c70b1205d40c480490a16068a028c029011604ec0a487ad00a2135c27883e505c1022e09d8149065628842d08907088606da00ac13701320f8400a813702761f3c0488291008e0d44015832b02021fd41a6839501161442080c0290fce03dc49d83e503f60712048c04111d204041a8802b065602440f58167024608ac13a416786a2011c437888b030e2052080c35100560cac4e1812d0a4a17cc0788527122a0c0a048c21706a20cac1fe855904f6160448384c4802b0f8409d8137012205f40c787cf11d6040426f804702ce0cac2308a2109f605cc11680150b42083c106820b0516241c359856d035505f61a8834f0fa104de09d813708f20f840a4819a826f077c0eb813b010211e41f088e911d600a445b8291139e1034102813703da02f40bd892b02fa095401e81fd13aa147429a87f50bc220520fec14300fe044422082bd03f908161958a1c826f04dc0a18828826f21bc1a7813704a6101c14781cb07ca212209bc815042e04dc44541fd80b2050c521840f0bde0b5422041df8b9611e20ebc13b03ae001c0a487ac83af04ec0a487ad027605241958a210b42241c0db413b83ae04ec43d41dd827602820ebc33f07c2220409dc13b03ae1cc209bc1370a91075e09d84c0833701044744187826226ec1738526827704ec0b4c3e1068e0d0c450413b827600a40c3889702d20e54075819a83ab06a44b98384830f0f8404d81d5067e061a0eac33f14460a420e2c4e3117104ee1f081c5027622844538345000e229209dc1c50f1e1f0c01488970bb604b409d8829114504de4868136838b026c1f0833f0389072600387ac838b08ec00388ea8347069c0d141b78efa1eb40db874c832708840c941b7808e082c4f5419b87ca22a20cbc1d10421051e3e280c481cb03940a3419188c6065c10285e304260cd20c5c1fd0a32286a05cc0b90389061e01488b682e700ac162416f80da1c32072c25d01ca1a9a0afc4d105f105464fd8a0b07261342069c2bf01a504e617882ed01b504be24b829b071504ae0e782e4821f0f7c1f288d2820300ac195893881bf0e1c06f40ff853a04aa03ac07502e503be248825a819f00f406740e1894216c206fca310a71037603882a2812f025c1f583df06fd023604684f707a9036e13781f500b502be05788dc80b7016c4ce828281a7043c44440d18196031e00c821c815f22a4195874a812f0fac46e408d85be0b6c22b406f872a0f52033c32d13f501061a48040809b0b7c25c404180de0134457806f00820d14037879b00de1cf403380a080fb099c255849a80cf01bc04d84730436115c02c809708aa106c20e86ab1196019c191892900f9019e04081dd0b520dbc1ed88d309ea019c4c2406f868a0f7423c83e1014211cc2e5821b08ae2394278833080d30ea41284067835203fc07e84ab091901462e58792809b0d1401488cb0682019c034806f009a00a444e803108e601441ab80290336275440789090a3204b448385e913ba07ec080845680d300a418881f900d101be046802910fd01361a0843100de0234014831101a2) (ReplayFast.packedGroup 6 0x364212802a804f021c028800d02c2052402381ac80330d0c05d808706ba0064013816703b606240ea804705fe10b40394019800207fc01c812304d2022407280138162021c06a80128003006401c828d010e0d7402884250996003401d8047000205a410581d1043e245c024852703d615f42aa8613087e265411985de80030064028803b007202c4023808707b6132c14680010556035c0e8821f00b607ac100861e80030aac0408087000202240888145027e052c10082a70b9a121424386350326188c224863109ae04a201dc08707b6132c1558039010200040448027016208140ce8111028a04fc077820103260892013c087001a05ba00cc0bb010e0d7408c8019004e059c0ed8131052e011c1244027810e0d740cb811902dd006608c81690176021c0ea800d804e00341ae8019004d00d61ed80d6804f0ea4212835d00e60374004854104ad008621681d4803300444ba401381960016002800b8a4e082c1ae85f1008900161058051084a070c2aa8343000a2a0c044803913860b240588119025a04fc1278293037a06e40aa81bf03a224f40ff804b0016283c02f809e80170174049825f009d00160fa81c300a215f4105855515060d0c035842506ba002c0ff84cb0322074421f8995037228dc1fa8005001e004c0aa815b02ba0a6414a8999074a085c01082550031008606280bf06ee0de407980f9031e060a00cc03b030207ac09b400b83860144105855515060d0c2c1806b084a0d740008019037e002c02e83770006013a005c11f076a00ec00581bd052604540898021014602dc096812f011e14a428a80350336011c013809a806b0ddc01a862107ea0252005c03b000a002c0078155122e14a428a809b03360ddc0a38034813703dc4c482f28033070c08f80510416155454183430b0610941ae83b5132a06e400981550526266408a8019016e026c0f9812f076e08aa04dc05d09be00d2001c02701ee000a028c0bb03b90116216820b06ba149c2f289171322023c022809b025a0e54190844f00dd000e2aa806b0006030402880a3001e06f414982b10452045205dc34903850236058811b13b609e2043c001041d02160e580ca80eb084400f81d680e307240fd405180d615544c980c080030bdc0188343000100ae038835b05520932000c2f70001006e09c815e8003061c020814d04a200c409281dd068e014400081ff0356132c00d82fd09be0f0c0158091072a021431780eb0821006e1a38051035600040ff84cb078600ac04481eb02de04c40488395010a03ac208860b0c3e0a94169862b055e18b2000c1e7068e01440d583c30056048c0f78091072a03ac00082fd09be18740bc81cd019500060f7812304d2006c11f824100020b1c04682268057079c05d8357010e00ac11081fe8057079c091802b026205ba015c32706ae00ac023803905fe26ac4cf892f04be0fdc293852901ea028c2c1859112ea0c242fc8169043a01d40704087864e0d5c0158157026205644d5892f0a4e14a41fd80f50b06096a028c1dd03ce270c09f8145025a02c408c8039068e020412f8091072a09b407581ab01fa07fc20884cb010e187c0f18263046e090c498862d12e60a0c17480cd04ca0142131c6ab0c6625cc1418437019a18bc13282fc81fb02c44ed80fd0505097e023832704fe267a024c161032e012212dc3090b5a0d52128c031068e092a126c2ff0c75079e0c381f505ee079c1268251072a03ac1f1810084a3049412681f91315093612681aa83cf092c0fa824d024a011c0f3424d868e00c20f3c1e7020d092e083823b87b606aa11cc26f08ea0bd426782f8845b10d453a422b823e07cc30d40b3816610d20d6c21f02d1017e0d6805e8453047c0ff42258416188a039c0730a4e26ea110c0cb032e05ba0afc4a302bd0546518815081cb046c072421f86ba087a00ac54912c20052017c02f0a0106c60d8808e843f082c48d827c81a70b64207402380460f42000c00101a5076600081d8843b0004349421380021baa108c00111bd083e00088da841b00043714205800219220ffc001111107f6000879e83f700043ce41f580021fba0efc0010dd9077600088d883b7000439f41d7800222c20eac00110d1073e00088d4838b000447041c180021fc20dbc001119906ae00088ca83470004468419d80021cea0cdc0010e59063e00086c68313000444f4187800222720bfc0010fb905f600087ec82f700043f941758002235a0b9c001119d05c600088e282df000440741698002200a0b3c00110210596000881282c300043ff4157800220320a4c0010e2d04ee0008808826f000443f412580021cf2083c00111a5040600088dc81fb000437240ef80021c82074c00110c50366000885881af000443240cb8002219a05ec00110d902e6000886a814f0004459409d80021f9204dc0010e65024e000883281230004457408b80021e42041c0011155018600086d280bb0004417405b800220ea028c0011085013e000871a80930004410404380022102019c0010f0100c6000879a805300043e4402385d60f3a00ac2590062000c05f8307001e00ca000c015000205a200dc1f314f2048c1348161003605ea00ac1dd00030174027805b002a022400080230052010a011c05b068e008a021c5cb068e1c1200ac0490002014400a80430132))) (q (q (ReplayFast.packedGroup 6 0x124c031815307be0292003c001001a01dc001800700120d040b38001001a01240048a2300ee001c09280250026073a004c001001a01dc0038125004a000c004800b039e059c009c021005d002e0048107030e000c0058169001a000c07f834502ad002e0068125004a00bc21680ca801300040068017030e00244b8832300ae0774000801b12e20c8c1ca8059001a0494012800300160fd403c85210a32142c482816f0196004c0ff81f104a6008c220400b801a0494012803506150026000800d030e006c092802500ee000c0048031006e147428a85850122007c19383630dae0c343db817b1292067c07880fb01ea0dbc1a283f5091e011c1d48371001607b4019400b8172084c00480310a322414290850b001a01dc01b8a45024a088c00581d9034205ac1fc8247036a030c0854017805a0004006818700360f0c09280250006291400c8017129201e42d485210a32123c285890502de08341078217003e0fe4048807f025a032c21681cb0f9606ec1a282cd040e0a7c0d5837100d20efc23e81a701520d7a00bc00d0786061c00c803501c600ac00b81ed07ea261c1348255024a00c428e85350bc207d201ac58b0a4600c64ea800c80570fd4006800303fe049401280790a4214642858905019605bc120802a805b006c00ec01d001900ae0008125001a0094009823d0f75006e00d8041078600340ee833f030e006402b401b803611d40274029801a000c0b781d30195006e000800d0082086c273801b144625c40c383230069006e02081dd002a0cfc0274017800605ba00ac00d008a061a006c001013200c2005c0010366010a004c0010006002a002c001043600ec2f789fb1416036c076839305de0b7c00d823905f5000e01480310072040c001800102020f7c00640038002000c0208053030e086c2f7804c800700040018125004a014c014801703fe061c01581f9006e015c002807912920d8c00a80f7123214741fa80930012145429a81ed02820bca015c029007a012c016802b021d00b6000802d009700e408040038052000c025834500b9012e000804b005b050c0874003805a012c00183d90355000e000814300a6061c0148051000500b600080530096061c17f8143024a009400b81ff0072068c0b8802d11e5012e5158039002e00a40254053867e0152025c001012e06140a180d2802f000404c8017006100ae000805300fe17bc01c89cf00c20664220401780aa00ac00b80410122077402d804a80ab00e4027c10107c606aa026c1f9006b015c0ee402b800200ac00b821b00b20194125402b8002005c10d805900ca17bc0208039010200ac4c180df067e180c17e845b000204141c380ab1462106c20e8435091a01f41d9402b8002005c055821b00b2019401c8081067e061c0fa89450a3a1614015836f140e043c057402b8002048402c8065146208b41e0841b009a116a00bc01d068a005a00ec0770079005e0008081006a017c0a1802b009e06bc232801d002e015408b82a103c1013e000814303d200e403582d9009e045c00e80c700ca28e4130821506da0822035c1850001018600089cf00de04cc2f74035800201dc02f806100d60494012807b0a3a14d40c28001043228340a18039024a0b6427c84e9022e11fc2438237046208d405183c90582110412a82f3006901ae00081430072019400e811705b20612030c085042d017e01c8096805b00b405e405d800200e402e8170809b180c0268969000100ae015800080bb001c0e2403b89da115a001c0010006073a01cc029007600e4025c33f030d00e6018805f0072012a01bc001006e001c02d80a680970004182805d007602040ee803d00ae086c19181f90096282c055823880bf017423a803d807a000202ec3450075016e2b481248097000413b8281027a071a01ec03d03b900ee000803b024a012c0c3805b0286091441481f9008e15fc142800480b700a4018803b030e012c0ee805185fe049402081ab0bea1464083820f0746032a027c001027a02d2025c001086200ec01481870496050c122882900e201160fc80568077000401d8245049500ee022834100750126000801f0121011e0008173003e020a022c0010052288c1a08001007a00da01dc0290076000401ec007041d00ee10181b680730004013801f031a077a01bc075000100d600081c1000e05ea019c92701a2033a017c11d110d00ae013801f03bd00a604c8000804f28c4030401581ee005411780270a92246428e80090a6a00ba013c0f704b200dc04581fb061a010428981fd00d6151c00f853d0066003c0d2816c802b0c9c00a808a80330c8c539800112e2041a008c011066e0422009c10d12fa04aa006c107028605ba000c0010051002e0b2801f027500160e0809d0082007c0bd4003800e05d2000c1c3068e06ac0e1808700020034028400182de001400080350006004a000c001000a0f6c0be4005800207d41a180870196001419180870016160c47c81868007021c216820b06ba0ddc01e8047122e000c293401386860b5a000c089007202ec00081ff02460d0c00c8027016204544e1825d052600ac0a780390686048c01389c301620454149802b0102004c0d4826b12a20414058848d011a06540b182fd07e500ae096808706ba04fc07381550056082c21681b08057021c0ea80ef01ae) (ReplayFast.packedGroup 3 0x3401280790a322414290850b0036086c0408077000604d44c68a4f0526002c0c3800502fe10a4269827103fe02740f48067065a17bc19f8399012e049c064815105850016000801d0016061c092800d004a15d405180790a32006c04083890ae2004c2148271004e0cfc04b83db08ea020c19680048027002c0c383db067e03a2005c125001a009403c8519120a26340fa8001001a015c191805b004e0c14092802500f214644828a4f052604d4290850b0036086c0408003002a00a42f789fb141607fc1cc826903d2032416080b3047500260068057024a009403c851f0a8a14842a5822303ca0ff40fb817711fe)) (q (ReplayFast.packedGroup 2 0x5bc0028041000e083a002c1dd003a0014009821700020034092802500f21464482800b149e15d400780a3026a00444c683af0012061c01f801500b20cb418e80ac802b0494006802501220d4c0c580ca80270034092802500f21464482801d001626340fa400b8036041a002c01d0036041c000801d024a) (ReplayFast.packedGroup 0 0x41a180048003061c000834900090006000800300d9001605080038006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16390 : (runProg 6 (evenMask 217) (s16390,get4 s16390 0) p16390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h48 h52 h68 h72 h80 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7316 u52 52) u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1151,(R Z2563 u52 52),Z3875⟩,⟨⟨(R u72 Z285 72),(R (R Z7674 u52 52) u116 116),(R u72 Z285 72),(R u72 Z285 72)⟩,(R u91 Z1388 91),(R u121 Z2932 121),(R (R Z6153 u52 52) u116 116)⟩,⟨(R (R Z612 u68 68) u80 80),(R u37 (R u1 Z1672 1) 37),(R Z3315 u112 112),(R (R Z6696 u52 52) u116 116)⟩,⟨Z934,(R u108 Z2147 108),Z3632,(R Z6974 u104 104)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7493 u85 85) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1200 u85 85),(R Z2644 u116 116),(R Z5106 u14 14)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R Z7755 u52 52) u116 116),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,Z1476,(R u57 (R u27 Z3015 27) 57),(R Z6369 u104 104)⟩,⟨Z707,(R (R Z1817 u97 97) u103 103),Z3378,(R (R (R Z6810 u68 68) u85 85) u104 104)⟩,⟨Z992,(R (R u108 Z2272 108) u112 112),Z3689,Z7022⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7544 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u72 Z1246 72),(R Z2801 u117 117),(R Z5986 u68 68)⟩,⟨⟨(R Z481 u14 14),(R (R Z7792 u52 52) u116 116),(R Z481 u14 14),(R Z481 u14 14)⟩,Z1548,Z3167,(R (R Z6518 u52 52) u116 116)⟩,⟨Z764,(R u102 (R u101 Z1937 101) 102),Z3449,(R (R Z6861 u68 68) u104 104)⟩,⟨Z1096,(R (R Z2378 u109 109) u112 112),Z3756,(R (R Z7124 u52 52) u116 116)⟩⟩,⟨⟨⟨Z149,(R Z7602 u85 85),Z149,Z149⟩,Z1344,Z2862,Z6067⟩,⟨⟨(R u27 Z532 27),(R Z7816 u104 104),(R u27 Z532 27),(R u27 Z532 27)⟩,Z1606,Z3204,(R (R (R Z6614 u52 52) u104 104) u116 116)⟩,⟨(R u65 Z866 65),(R (R Z2034 u8 8) u38 38),Z3546,(R Z6946 u85 85)⟩,⟨Z1112,(R u48 (R u16 Z2450 16) 48),Z3816,(R (R Z7244 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z7362 u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1163,(R Z2588 u116 116),Z4937⟩,⟨⟨Z300,(R (R (R Z7708 u52 52) u104 104) u116 116),Z300,Z300⟩,(R u27 Z1399 27),(R u121 Z2941 121),(R (R Z6218 u52 52) u116 116)⟩,⟨(R Z640 u14 14),(R Z1734 u38 38),Z3322,(R (R (R Z6727 u52 52) u68 68) u116 116)⟩,⟨(R u27 Z941 27),(R u108 Z2158 108),Z3639,Z6989⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7509,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1214,(R u37 Z2710 37),(R Z5127 u14 14)⟩,⟨⟨(R u1 Z417 1),(R (R Z7765 u52 52) u116 116),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1499 u85 85),(R u121 (R u91 Z3041 91) 121),(R (R Z6387 u52 52) u116 116)⟩,⟨(R Z721 u80 80),Z1825,Z3385,(R (R (R Z6835 u52 52) u68 68) u116 116)⟩,⟨Z1006,(R u37 Z2285 37),Z3696,Z7028⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7556,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 (R u27 Z1269 27) 57),Z2824,(R (R Z6000 u68 68) u104 104)⟩,⟨⟨Z488,(R Z7803 u104 104),Z488,Z488⟩,(R u27 Z1554 27),Z3176,Z6550⟩,⟨Z770,(R u102 (R u101 Z1941 101) 102),Z3491,(R (R (R Z6879 u52 52) u68 68) u116 116)⟩,⟨Z1100,(R u48 Z2389 48),Z3775,(R (R (R Z7148 u52 52) u104 104) u116 116)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7609 u85 85) u104 104),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1350,Z2873,Z6079⟩,⟨⟨(R u91 Z554 91),(R (R Z7837 u52 52) u116 116),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u16 Z1622 16),Z3210,(R Z6619 u104 104)⟩,⟨Z885,(R u57 Z2080 57),Z3566,Z6950⟩,⟨Z1132,(R u57 Z2493 57),Z3824,(R (R Z7261 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7374 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1173,(R Z2593 u116 116),(R Z5077 u14 14)⟩,⟨⟨(R u72 Z331 72),(R (R Z7728 u52 52) u116 116),(R u72 Z331 72),(R u72 Z331 72)⟩,(R u91 Z1425 91),(R u57 Z2955 57),Z6254⟩,⟨(R (R Z666 u69 69) u109 109),Z1765,Z3351,(R Z6754 u68 68)⟩,⟨(R u91 Z971 91),(R u108 Z2197 108),Z3645,(R Z7001 u104 104)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7527 u52 52) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u72 Z1230 72),Z2753,(R Z5185 u14 14)⟩,⟨⟨(R u65 Z437 65),(R Z7773 u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1505,(R u57 Z3111 57),(R (R Z6417 u85 85) u104 104)⟩,⟨(R u16 Z726 16),(R u37 Z1879 37),Z3410,(R (R (R Z6844 u52 52) u68 68) u116 116)⟩,⟨(R Z1036 u68 68),(R u37 Z2294 37),Z3713,Z7035⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7563 u52 52) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u121 (R u91 Z1295 91) 121),Z2850,Z6034⟩,⟨⟨Z508,(R Z7807 u104 104),Z508,Z508⟩,(R u91 Z1580 91),Z3188,Z6566⟩,⟨(R u48 (R u16 Z784 16) 48),(R u37 Z1962 37),Z3512,(R Z6909 u104 104)⟩,⟨Z1104,(R (R (R Z2430 u103 103) u109 109) u112 112),Z3786,Z7161⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z7623 u52 52) u85 85) u116 116),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1378 91),Z2887,(R (R Z6087 u52 52) u116 116)⟩,⟨⟨Z565,(R (R Z7844 u52 52) u116 116),Z565,Z565⟩,Z1645,Z3245,(R (R Z6658 u52 52) u116 116)⟩,⟨Z898,Z2122,Z3575,Z6956⟩,⟨Z1136,(R u121 Z2529 121),Z3839,(R Z7269 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7392 u52 52) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R Z2616 u52 52),(R Z5091 u14 14)⟩,⟨⟨(R u72 Z382 72),(R Z7742 u104 104),(R u72 Z382 72),(R u72 Z382 72)⟩,Z1456,(R u121 Z2982 121),(R (R Z6280 u52 52) u116 116)⟩,⟨Z702,Z1789,Z3372,(R Z6796 u68 68)⟩,⟨(R u91 Z980 91),(R u108 Z2205 108),Z3665,(R Z7011 u104 104)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7540 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u72 Z1239 72),(R Z2774 u38 38),Z5421⟩,⟨⟨Z455,Z7786,Z455,Z455⟩,(R Z1524 u14 14),(R u121 Z3132 121),(R (R (R Z6436 u52 52) u85 85) u116 116)⟩,⟨(R u16 Z732 16),(R u37 Z1883 37),Z3441,(R (R Z6857 u68 68) u104 104)⟩,⟨Z1066,(R u48 Z2332 48),Z3721,(R (R Z7091 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7589 u85 85) u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1324,(R Z2857 u103 103),Z6059⟩,⟨⟨(R u27 Z518 27),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1592 91),Z3198,Z6580⟩,⟨(R u1 Z840 1),(R u37 Z1972 37),Z3524,(R Z6924 u104 104)⟩,⟨Z1108,(R u48 Z2438 48),Z3810,(R Z7207 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z7630 u85 85),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,(R u91 Z1383 91),(R u57 Z2914 57),Z6093⟩,⟨(R u16 Z577 16),(R Z1655 u80 80),Z3259,(R (R Z6676 u52 52) u116 116)⟩,⟨Z930,Z2136,Z3603,(R Z6962 u85 85)⟩,⟨Z1141,Z2551,Z3861,(R (R Z7283 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7324 u85 85) u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1152,Z2577,Z3881⟩,⟨⟨(R u72 Z287 72),(R Z7697 u104 104),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u91 Z1393 91),(R u121 Z2933 121),(R (R Z6155 u52 52) u116 116)⟩,⟨Z618,(R u37 (R u1 Z1678 1) 37),(R Z3316 u112 112),(R Z6721 u68 68)⟩,⟨Z935,Z2150,Z3633,(R (R Z6978 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z7497 u52 52) u85 85) u116 116),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1201,Z2646,(R Z5113 u14 14)⟩,⟨⟨Z406,(R (R Z7759 u52 52) u116 116),Z406,Z406⟩,Z1483,(R u121 (R u91 Z3029 91) 121),(R Z6371 u104 104)⟩,⟨Z714,Z1818,Z3380,(R (R (R (R Z6814 u52 52) u68 68) u85 85) u116 116)⟩,⟨Z995,(R u37 Z2278 37),Z3690,(R (R Z7023 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z7545 u104 104),(R Z87 u68 68),(R Z87 u68 68)⟩,(R u72 Z1247 72),Z2806,(R Z5990 u68 68)⟩,⟨⟨(R Z482 u14 14),(R (R Z7793 u52 52) u116 116),(R Z482 u14 14),(R Z482 u14 14)⟩,Z1550,Z3172,(R (R Z6520 u52 52) u116 116)⟩,⟨Z765,(R u102 (R u101 Z1938 101) 102),Z3470,(R (R (R Z6870 u52 52) u68 68) u116 116)⟩,⟨Z1097,Z2382,Z3763,(R (R Z7133 u52 52) u116 116)⟩⟩,⟨⟨⟨Z161,(R (R Z7606 u85 85) u104 104),Z161,Z161⟩,Z1345,Z2863,(R Z6069 u104 104)⟩,⟨⟨(R u91 Z541 91),(R Z7817 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u16 Z1609 16),Z3206,(R (R (R Z6615 u52 52) u104 104) u116 116)⟩,⟨(R u65 Z872 65),(R u57 Z2067 57),Z3550,Z6947⟩,⟨Z1113,(R u48 (R u16 Z2451 16) 48),Z3817,(R (R Z7253 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7366 u52 52) u116 116),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1164,(R Z2589 u116 116),(R Z5071 u14 14)⟩,⟨⟨(R Z322 u8 8),(R (R Z7719 u52 52) u116 116),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1402 27),(R u121 Z2943 121),(R (R Z6220 u52 52) u116 116)⟩,⟨(R Z642 u14 14),(R Z1735 u38 38),Z3326,(R Z6736 u68 68)⟩,⟨(R u27 Z945 27),Z2168,Z3641,Z6990⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7516,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1224 u8 8),(R u37 Z2714 37),(R Z5136 u14 14)⟩,⟨⟨(R u1 Z424 1),(R Z7770 u104 104),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1500,(R u108 Z3094 108),(R (R Z6388 u52 52) u116 116)⟩,⟨(R Z723 u80 80),Z1831,Z3386,(R Z6839 u68 68)⟩,⟨(R Z1011 u52 52),(R u37 Z2287 37),Z3707,(R (R Z7031 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7557 u52 52) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 (R u27 Z1270 27) 57),Z2827,(R Z6006 u68 68)⟩,⟨⟨Z491,(R (R (R Z7804 u52 52) u104 104) u116 116),Z491,Z491⟩,(R u27 Z1558 27),Z3178,(R (R Z6554 u52 52) u116 116)⟩,⟨(R Z771 u80 80),(R u37 Z1959 37),Z3495,(R (R (R Z6880 u52 52) u68 68) u116 116)⟩,⟨Z1101,Z2394,Z3776,(R Z7150 u104 104)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z7610 u85 85) u104 104),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1352,Z2874,Z6082⟩,⟨⟨(R u91 Z555 91),(R (R Z7838 u52 52) u116 116),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1628,Z3211,(R Z6623 u104 104)⟩,⟨Z887,(R u121 Z2106 121),Z3568,(R Z6951 u104 104)⟩,⟨Z1133,(R u57 Z2497 57),Z3830,Z7262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7375 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1174,Z2594,(R Z5088 u14 14)⟩,⟨⟨(R u72 Z332 72),(R (R Z7729 u52 52) u116 116),(R u72 Z332 72),(R u72 Z332 72)⟩,Z1447,(R u57 Z2956 57),(R Z6261 u104 104)⟩,⟨(R (R Z668 u69 69) u109 109),Z1786,Z3352,(R (R Z6756 u68 68) u104 104)⟩,⟨(R u91 Z973 91),(R u108 Z2198 108),Z3651,(R (R Z7005 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7531 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u72 Z1233 72),Z2754,(R Z5188 u14 14)⟩,⟨⟨(R u65 Z441 65),(R Z7774 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1507,(R u57 Z3112 57),(R Z6427 u85 85)⟩,⟨(R u16 Z727 16),(R u37 Z1880 37),Z3413,(R (R Z6848 u68 68) u104 104)⟩,⟨(R (R Z1040 u68 68) u116 116),(R u37 Z2296 37),Z3715,(R Z7045 u104 104)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7575 u85 85),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 (R u91 Z1296 91) 121),(R (R Z2853 u103 103) u117 117),Z6045⟩,⟨⟨Z509,(R (R (R Z7808 u52 52) u104 104) u116 116),Z509,Z509⟩,(R u91 Z1585 91),Z3194,(R Z6572 u104 104)⟩,⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R u37 Z1969 37),Z3517,(R (R Z6913 u52 52) u116 116)⟩,⟨Z1105,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3789,(R (R Z7167 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1379 91),Z2889,Z6089⟩,⟨⟨(R u16 Z566 16),(R (R Z7845 u52 52) u116 116),(R u16 Z566 16),(R u16 Z566 16)⟩,Z1647,Z3246,(R (R Z6659 u52 52) u116 116)⟩,⟨Z904,Z2126,Z3579,Z6957⟩,⟨Z1138,(R (R Z2537 u97 97) u117 117),Z3840,(R Z7270 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7393 u52 52) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1184,Z2632,(R Z5093 u14 14)⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R Z7743 u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,Z1457,Z2998,(R Z6350 u85 85)⟩,⟨Z703,(R (R Z1812 u97 97) u103 103),Z3373,(R (R Z6798 u68 68) u104 104)⟩,⟨(R u91 Z982 91),(R u108 Z2253 108),Z3666,(R (R (R Z7012 u52 52) u104 104) u116 116)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7541 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u72 Z1241 72),(R Z2776 u38 38),Z5462⟩,⟨⟨Z459,(R (R Z7787 u52 52) u116 116),Z459,Z459⟩,(R Z1526 u14 14),(R u121 Z3138 121),(R (R Z6478 u52 52) u116 116)⟩,⟨(R u16 Z733 16),(R u37 Z1885 37),Z3443,(R (R Z6858 u68 68) u104 104)⟩,⟨Z1067,Z2335,Z3722,(R (R Z7099 u85 85) u104 104)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1329,(R (R Z2858 u103 103) u117 117),Z6062⟩,⟨⟨(R u27 Z522 27),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1596 91),Z3199,(R (R Z6586 u52 52) u116 116)⟩,⟨(R u1 Z842 1),(R u37 Z1973 37),Z3525,Z6926⟩,⟨Z1109,(R u48 (R u16 Z2439 16) 48),Z3811,(R (R Z7211 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7648 u52 52) u116 116),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1384 91),(R u57 Z2926 57),Z6094⟩,⟨(R u16 Z582 16),(R Z1656 u80 80),Z3260,(R (R Z6690 u52 52) u116 116)⟩,⟨Z931,Z2137,Z3613,(R (R Z6963 u85 85) u104 104)⟩,⟨Z1148,Z2558,Z3866,(R (R Z7287 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z7328 u52 52) u85 85) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1158,Z2586,(R Z4905 u14 14)⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R (R Z7701 u52 52) u116 116),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,(R u27 Z1395 27),(R u121 Z2935 121),Z6194⟩,⟨Z637,Z1712,Z3317,(R Z6722 u68 68)⟩,⟨Z936,(R u108 Z2155 108),Z3635,Z6979⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7498 u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1208,(R u37 Z2703 37),(R Z5115 u14 14)⟩,⟨⟨(R u1 Z408 1),(R (R Z7763 u52 52) u116 116),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1494 u85 85),(R u121 (R u91 Z3038 91) 121),(R (R Z6385 u52 52) u116 116)⟩,⟨Z716,Z1819,Z3382,(R Z6819 u68 68)⟩,⟨Z1001,(R u37 Z2281 37),Z3691,Z7024⟩⟩,⟨⟨⟨Z88,(R (R Z7553 u52 52) u116 116),Z88,Z88⟩,(R u57 (R u27 Z1258 27) 57),Z2807,(R (R Z5997 u68 68) u104 104)⟩,⟨⟨(R Z484 u14 14),Z7794,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1551,Z3173,Z6534⟩,⟨Z766,(R u102 (R u101 Z1939 101) 102),Z3472,(R (R (R Z6874 u52 52) u68 68) u116 116)⟩,⟨Z1098,(R u48 Z2383 48),Z3769,(R Z7137 u104 104)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7607 u85 85) u104 104),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1347,Z2867,(R Z6071 u104 104)⟩,⟨⟨(R u91 Z544 91),(R (R Z7833 u52 52) u116 116),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u16 Z1618 16),Z3208,(R (R (R Z6616 u52 52) u104 104) u116 116)⟩,⟨(R Z878 u85 85),(R u57 Z2070 57),Z3551,Z6948⟩,⟨Z1114,(R u48 (R u16 Z2455 16) 48),Z3820,(R Z7257 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z7371 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1167,(R Z2590 u116 116),(R Z5074 u14 14)⟩,⟨⟨(R Z323 u8 8),(R (R Z7723 u52 52) u116 116),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1422 91),(R u121 Z2945 121),Z6238⟩,⟨(R Z643 u14 14),(R Z1737 u38 38),Z3327,(R (R (R Z6744 u52 52) u68 68) u116 116)⟩,⟨(R u27 Z954 27),Z2170,Z3642,Z6996⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7518 u52 52) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1225 u8 8),(R u37 Z2716 37),(R Z5146 u14 14)⟩,⟨⟨Z429,(R Z7771 u104 104),Z429,Z429⟩,Z1501,(R u108 Z3097 108),(R Z6406 u85 85)⟩,⟨Z724,(R u108 Z1846 108),Z3390,(R (R Z6840 u68 68) u104 104)⟩,⟨Z1016,(R u37 Z2290 37),Z3708,(R (R Z7032 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7561 u52 52) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 (R u91 Z1284 91) 121),Z2829,(R (R (R Z6014 u52 52) u68 68) u116 116)⟩,⟨⟨Z506,(R Z7805 u104 104),Z506,Z506⟩,(R u27 Z1564 27),Z3181,Z6558⟩,⟨(R Z773 u80 80),(R u37 Z1960 37),Z3508,(R (R Z6897 u52 52) u116 116)⟩,⟨Z1102,Z2427,Z3780,(R Z7151 u104 104)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7611 u85 85) u104 104),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1356,Z2875,(R (R Z6085 u52 52) u116 116)⟩,⟨⟨(R u91 Z557 91),(R (R Z7839 u52 52) u116 116),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1636,Z3239,(R Z6624 u104 104)⟩,⟨Z890,(R (R Z2112 u97 97) u109 109),Z3572,Z6953⟩,⟨Z1134,Z2511,Z3833,(R Z7267 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7384 u52 52) u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1180,Z2606,(R Z5089 u14 14)⟩,⟨⟨(R u72 Z334 72),(R Z7733 u104 104),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1449,(R u121 Z2973 121),(R Z6263 u104 104)⟩,⟨(R (R Z669 u69 69) u109 109),Z1787,Z3353,(R (R (R Z6760 u52 52) u68 68) u116 116)⟩,⟨(R u91 Z977 91),(R u108 Z2201 108),Z3661,Z7006⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7535 u52 52) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u72 Z1235 72),Z2760,(R Z5192 u14 14)⟩,⟨⟨(R u65 Z443 65),(R Z7775 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1511,(R u57 Z3117 57),(R Z6428 u85 85)⟩,⟨(R u16 Z728 16),(R u37 Z1881 37),Z3415,(R (R (R Z6852 u52 52) u68 68) u116 116)⟩,⟨Z1063,Z2329,Z3716,(R (R Z7049 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7579 u85 85),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1307,(R (R Z2855 u103 103) u117 117),Z6047⟩,⟨⟨Z510,(R Z7809 u104 104),Z510,Z510⟩,(R u91 Z1590 91),Z3196,Z6577⟩,⟨Z830,(R u37 Z1970 37),Z3519,Z6921⟩,⟨Z1106,(R (R Z2434 u103 103) u109 109),Z3791,(R (R Z7184 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u91 Z1380 91),Z2894,Z6090⟩,⟨⟨(R u16 Z570 16),(R (R Z7849 u52 52) u116 116),(R u16 Z570 16),(R u16 Z570 16)⟩,Z1650,Z3251,Z6667⟩,⟨Z906,Z2134,Z3598,(R Z6959 u85 85)⟩,⟨Z1139,Z2541,Z3841,(R (R Z7279 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7395,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1194,Z2639,(R Z5096 u14 14)⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R (R Z7744 u52 52) u104 104) u116 116),(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,Z1461,(R u57 (R u27 Z3012 27) 57),Z6358⟩,⟨Z704,(R (R Z1813 u97 97) u103 103),Z3375,(R (R (R Z6802 u52 52) u68 68) u116 116)⟩,⟨Z985,(R u108 Z2264 108),Z3668,(R Z7013 u104 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u72 Z1243 72),(R Z2777 u38 38),(R Z5966 u68 68)⟩,⟨⟨Z475,Z7788,Z475,Z475⟩,Z1545,(R u121 Z3144 121),Z6494⟩,⟨Z761,(R (R u37 Z1888 37) u38 38),Z3446,(R (R (R (R Z6859 u52 52) u68 68) u104 104) u116 116)⟩,⟨Z1068,(R (R Z2354 u14 14) u38 38),Z3724,(R (R (R Z7103 u52 52) u85 85) u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7597 u85 85) u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1330,Z2859,Z6065⟩,⟨⟨(R u27 Z528 27),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u91 Z1597 91),Z3200,(R Z6607 u104 104)⟩,⟨(R u1 Z849 1),(R u37 Z1974 37),Z3539,(R (R Z6928 u52 52) u116 116)⟩,⟨Z1110,(R u48 (R u16 Z2444 16) 48),Z3813,(R (R Z7219 u85 85) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z7649,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,(R u91 Z1385 91),(R u57 Z2929 57),Z6095⟩,⟨(R u108 Z595 108),(R Z1658 u80 80),Z3291,(R (R Z6692 u52 52) u116 116)⟩,⟨Z932,(R Z2140 u44 44),Z3615,(R (R (R Z6967 u52 52) u85 85) u116 116)⟩,⟨Z1149,Z2560,Z3868,(R (R Z7288 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7354 u104 104),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1161,Z2587,(R Z4906 u14 14)⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z7702,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,(R u27 Z1396 27),(R u121 Z2939 121),Z6210⟩,⟨(R Z639 u14 14),Z1726,Z3321,(R (R Z6723 u68 68) u104 104)⟩,⟨(R u27 Z938 27),(R u108 Z2156 108),Z3637,Z6986⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7508 u52 52) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1210,(R u37 Z2706 37),(R Z5116 u14 14)⟩,⟨⟨(R u1 Z411 1),(R (R Z7764 u52 52) u116 116),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1495 u85 85),(R u121 (R u91 Z3040 91) 121),(R (R Z6386 u52 52) u116 116)⟩,⟨(R Z719 u80 80),Z1822,Z3384,(R (R (R Z6825 u52 52) u68 68) u116 116)⟩,⟨Z1003,(R u37 Z2284 37),Z3694,(R (R Z7027 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7554,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u57 (R u27 Z1267 27) 57),Z2813,(R (R Z5999 u68 68) u104 104)⟩,⟨⟨(R Z485 u14 14),Z7795,(R Z485 u14 14),(R Z485 u14 14)⟩,Z1552,Z3174,(R Z6539 u104 104)⟩,⟨Z768,(R u102 (R u101 Z1940 101) 102),Z3489,(R (R (R Z6878 u52 52) u68 68) u116 116)⟩,⟨Z1099,(R u48 Z2386 48),Z3774,(R Z7146 u104 104)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1349,Z2869,Z6077⟩,⟨⟨(R u91 Z550 91),Z7836,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u16 Z1620 16),Z3209,(R Z6617 u104 104)⟩,⟨Z883,(R u57 Z2076 57),Z3564,Z6949⟩,⟨Z1115,(R u57 Z2490 57),Z3823,Z7259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1168,(R Z2591 u116 116),(R Z5076 u14 14)⟩,⟨⟨(R Z324 u8 8),(R (R Z7727 u52 52) u116 116),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1423 91),(R u57 Z2954 57),Z6250⟩,⟨(R Z665 u69 69),(R Z1762 u97 97),Z3341,(R Z6745 u68 68)⟩,⟨(R u91 Z967 91),(R Z2193 u44 44),Z3644,(R (R Z6997 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7523 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1227 u8 8),(R u37 Z2720 37),(R Z5181 u14 14)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z7772 u52 52) u104 104) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1502,(R Z3100 u116 116),(R Z6410 u85 85)⟩,⟨(R u16 Z725 16),(R (R (R Z1867 u68 68) u104 104) u116 116),Z3403,(R Z6843 u68 68)⟩,⟨Z1026,(R u37 Z2291 37),Z3712,(R (R Z7033 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7562 u52 52) u116 116),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 (R u91 Z1293 91) 121),Z2832,(R (R (R Z6016 u52 52) u68 68) u116 116)⟩,⟨⟨Z507,(R Z7806 u104 104),Z507,Z507⟩,(R u27 Z1570 27),Z3187,Z6562⟩,⟨(R Z775 u80 80),(R u37 Z1961 37),Z3509,(R Z6904 u85 85)⟩,⟨Z1103,(R (R (R Z2429 u103 103) u109 109) u112 112),Z3784,(R (R Z7159 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z7619 u52 52) u85 85) u116 116),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u27 Z1377 27),Z2879,(R (R Z6086 u52 52) u116 116)⟩,⟨⟨Z560,(R (R Z7843 u52 52) u116 116),Z560,Z560⟩,Z1641,Z3240,(R (R Z6657 u52 52) u116 116)⟩,⟨Z896,Z2117,Z3574,(R (R Z6955 u52 52) u116 116)⟩,⟨Z1135,(R u121 Z2516 121),Z3835,(R (R (R Z7268 u52 52) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7388 u52 52) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1181,Z2613,(R Z5090 u14 14)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z7737 u52 52) u116 116),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1455,(R u121 Z2980 121),(R (R Z6278 u52 52) u116 116)⟩,⟨(R (R Z670 u69 69) u109 109),Z1788,Z3359,(R (R Z6771 u68 68) u104 104)⟩,⟨(R u91 Z979 91),(R u108 Z2203 108),Z3663,(R Z7010 u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7536,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u72 Z1237 72),Z2766,Z5316⟩,⟨⟨(R u65 Z450 65),(R (R Z7783 u52 52) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1513,(R u57 Z3124 57),(R (R (R Z6434 u52 52) u85 85) u116 116)⟩,⟨(R u16 Z729 16),(R u37 Z1882 37),Z3417,(R Z6853 u68 68)⟩,⟨Z1065,(R u48 Z2330 48),Z3718,(R Z7060 u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7584 u52 52) u85 85) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1319,(R (R Z2856 u103 103) u117 117),Z6057⟩,⟨⟨Z511,(R Z7810 u104 104),Z511,Z511⟩,(R u91 Z1591 91),Z3197,Z6579⟩,⟨(R u1 Z836 1),(R u37 Z1971 37),Z3521,Z6922⟩,⟨Z1107,(R u48 Z2437 48),Z3792,Z7205⟩⟩,⟨⟨⟨Z247,(R (R (R Z7629 u52 52) u85 85) u116 116),Z247,Z247⟩,(R u91 Z1381 91),Z2900,Z6091⟩,⟨⟨(R u16 Z576 16),(R (R Z7850 u52 52) u116 116),(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1653 u80 80),Z3257,(R (R Z6674 u52 52) u116 116)⟩,⟨Z908,Z2135,Z3602,(R Z6961 u85 85)⟩,⟨Z1140,Z2547,Z3854,Z7281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7489 u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1199,(R Z2642 u116 116),(R Z5100 u14 14)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R Z7745 u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,Z1467,(R u57 (R u27 Z3014 27) 57),Z6362⟩,⟨Z705,(R (R Z1814 u97 97) u103 103),Z3376,(R (R Z6808 u68 68) u85 85)⟩,⟨Z989,(R (R u108 Z2271 108) u112 112),Z3670,(R Z7014 u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7543 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u72 Z1244 72),(R Z2778 u38 38),(R (R Z5978 u68 68) u85 85)⟩,⟨⟨(R Z480 u14 14),(R (R Z7791 u52 52) u116 116),(R Z480 u14 14),(R Z480 u14 14)⟩,Z1547,Z3158,Z6498⟩,⟨Z763,(R u102 (R u101 Z1936 101) 102),Z3447,(R (R Z6860 u68 68) u104 104)⟩,⟨Z1095,(R u102 Z2375 102),Z3746,Z7115⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z7601 u52 52) u85 85) u116 116),(R Z139 u68 68),(R Z139 u68 68)⟩,Z1331,Z2861,Z6066⟩,⟨⟨(R u27 Z531 27),(R Z7815 u104 104),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1598 91),Z3203,(R (R (R Z6613 u52 52) u104 104) u116 116)⟩,⟨(R u65 Z859 65),(R u48 Z2019 48),Z3545,Z6929⟩,⟨Z1111,(R u48 (R u16 Z2445 16) 48),Z3814,(R (R (R Z7223 u52 52) u85 85) u116 116)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),(R (R (R Z7663 u52 52) u104 104) u116 116),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,(R u91 Z1387 91),(R u121 Z2931 121),Z6098⟩,⟨(R u108 Z607 108),(R u37 (R u1 Z1666 1) 37),(R Z3314 u112 112),(R (R Z6694 u52 52) u116 116)⟩,⟨Z933,(R u108 Z2144 108),Z3620,(R Z6969 u85 85)⟩,⟨Z1150,Z2561,Z3873,(R Z7312 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16390 ok16390)
