import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s37690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 774706006990356510) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 135801497845808) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051105) (lf 7305631313796454940698) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 112711552966797) (lf 3195211) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716705222793) (lf 8264852999531353325596) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466157489772093634) (lf 6493884492663606050824) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 1071944679627030560) (lf 1925227) (lf 1925227))) (node (node (lf 88520954929289) (lf 3416479) (lf 88520954929289) (lf 88520954929289)) (node (lf 7084346957107568115856) (lf 9371900862525073948744) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8043744303020015894674) (lf 8781532959386884407304) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 990895278289190972) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454287) (lf 1116999921515298860) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622745) (lf 98416625664014) (lf 12416622745) (lf 12416622745)) (node (lf 8255168603) (lf 999876089399083020) (lf 8255168603) (lf 8255168603)) (lf 139104664395965))) (node (node (node (lf 106663500726406) (lf 3326241) (lf 106663500726406) (lf 106663500726406)) (node (lf 99517413499043) (lf 864785696119324716) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 103366106546236) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 7305703371390492999706) (lf 6913040483) (lf 6913040483))) (node (node (lf 87970662154376) (lf 3424599) (lf 87970662154376) (lf 87970662154376)) (node (lf 33538393350157) (lf 8412670146501176623132) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512009) (lf 74772159512584) (lf 13490512009) (lf 13490512009)) (node (lf 827437) (lf 8117414159328276348964) (lf 827437) (lf 827437))) (node (node (lf 50029725442067) (lf 109964250185800) (lf 50029725442067) (lf 50029725442067)) (node (lf 64325524299813) (lf 9372081019704308629600) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443416773) (lf 1071931486695702536) (lf 16443416773) (lf 16443416773)) (node (lf 16712114405) (lf 990899678751719492) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076311) (lf 878307492936286266) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107355) (lf 806234503587856410) (lf 12685107355) (lf 12685107355)) (node (lf 53332555816989) (lf 738678302235164686) (lf 53332555816989) (lf 53332555816989)) (lf 1148553160883421374))) (node (node (node (lf 13355786375) (lf 3375413) (lf 13355786375) (lf 13355786375)) (node (lf 11745435815) (lf 1008908580776837178) (lf 11745435815) (lf 11745435815)) (node (lf 106115557105825) (lf 108859637760070) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 891797397205205018) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14295670937) (lf 3514795) (lf 14295670937) (lf 14295670937)) (node (lf 103915460010125) (lf 8264916051025648255006) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794243) (lf 6936696422425988169736) (lf 1794243) (lf 1794243)) (node (lf 1144045712696983726) (lf 8781641061171104284708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 33537319477275) (lf 878307490923020316) (lf 33537319477275) (lf 33537319477275)) (node (lf 466967) (lf 98415418146824) (lf 466967) (lf 466967)) (node (lf 122609976533143) (lf 6051252709085342334988) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 120954869743696) (lf 2023655) (lf 2023655))) (node (node (lf 10625756950164884652056) (lf 1117002671837872200) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860077) (lf 882803943993278496) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344076) (lf 882802288551657486) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889394241))) (node (node (node (lf 756688309946753158) (lf 3178813) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 10920688686960707141640) (lf 1144031962760986710) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 55531042054213) (lf 135805658841168) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999717) (lf 7231916398394055458848) (lf 16711999717) (lf 16711999717))) (node (node (lf 10671546515) (lf 3424627) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622125) (lf 9371846803936382615596) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 7231916385199915925512) (lf 7449862223) (lf 7449862223)) (node (lf 974965) (lf 990888681219424304) (lf 974965) (lf 974965))) (node (node (lf 14832345243) (lf 878296496611885096) (lf 14832345243) (lf 14832345243)) (node (lf 2023591) (lf 806241099718197260) (lf 2023591) (lf 2023591)) (node (lf 16711852185) (lf 792710505600253964) (lf 16711852185) (lf 16711852185)) (lf 16980599019)) (node (node (lf 106113677861009) (lf 1135032463510175844) (lf 106113677861009) (lf 106113677861009)) (node (lf 103916399665309) (lf 891811143516471332) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658223678075989245982) (lf 999907975236206606) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326217)))) (node (node (node (node (lf 155655) (lf 3244315) (lf 155655) (lf 155655)) (node (lf 24741763391523) (lf 900806796556959774) (lf 24741763391523) (lf 24741763391523)) (node (lf 4362592287) (lf 1071955129416925232) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 8781370839695903424538) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 918828892453732493) (lf 3342667) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 6789194545579406164104) (lf 8264898035527627112476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466157489704943750) (lf 630578719991365640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943843) (lf 8781650066171335786528) (lf 16040943843) (lf 16040943843))) (node (node (lf 1319065) (lf 3408255) (lf 1319065) (lf 1319065)) (node (lf 864788446912512144) (lf 9298185943824139583560) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12544308438262509879364) (lf 8191246156226359771144) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056518695862450) (lf 8781641074365243818044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165839) (lf 1026927929101942830) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711688377) (lf 98418102239246) (lf 16711688377) (lf 16711688377)) (node (lf 14967087323) (lf 8781641047976964751372) (lf 14967087323) (lf 14967087323)) (lf 1139548161054572732))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 1008900884195442732) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 107757508788275) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 7231970438291049119770) (lf 15504023779) (lf 15504023779))) (node (node (lf 792721505079361672) (lf 3178845) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4094009381) (lf 8412724189696705167388) (lf 4094009381) (lf 4094009381)) (node (lf 1646729) (lf 74775380738056) (lf 1646729) (lf 1646729)) (node (lf 1957999) (lf 8191237164420267802660) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957988797898440714) (lf 125357412974692) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11363716797751741530148) (lf 630578722608611336) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443482325) (lf 76971182768140) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 990900775847329862) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104918) (lf 1135014320964337722) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001528610971) (lf 98416626106394) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332555767837) (lf 87966299193358) (lf 53332555767837) (lf 53332555767837)) (lf 70927023841377))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 1008911879311720512) (lf 15503515811) (lf 15503515811)) (node (lf 869299194305118368) (lf 1071965570952183878) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 134705543946405) (lf 84670985928730) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 116560313385106) (lf 3457383) (lf 116560313385106) (lf 116560313385106)) (node (lf 61026049777679) (lf 9371846796239801221150) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 8117288043145546956808) (lf 14832738501) (lf 14832738501)) (node (lf 9372022478413690945710) (lf 1071946879858491428) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51131384569883) (lf 1008913529384468508) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515699) (lf 999897532694511624) (lf 1515699) (lf 1515699)) (node (lf 16711868629) (lf 7305631306099873546252) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 8781650099156684619868) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 106113677910173) (lf 1117009268907638868) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311917) (lf 87968916832288) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298154428528259072156) (lf 96765613572110) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8657838145))) (node (node (node (lf 900812294652559497) (lf 3178821) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318121824421) (lf 1135030261064368224) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940565910645915652) (lf 16576938064) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711999657) (lf 7231970441589584003104) (lf 16711999657) (lf 16711999657))) (node (node (lf 14429642887) (lf 3252619) (lf 14429642887) (lf 14429642887)) (node (lf 3288703017) (lf 9372062976718496792620) (lf 3288703017) (lf 3288703017)) (node (lf 16040714439) (lf 8191147077034557440008) (lf 16040714439) (lf 16040714439)) (node (lf 1007699) (lf 8191345257408394657840) (lf 1007699) (lf 1007699))) (node (node (lf 10805813389) (lf 954870334661230632) (lf 10805813389) (lf 10805813389)) (node (lf 4362543157) (lf 76973800554508) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 8117414146134136815628) (lf 16711753881) (lf 16711753881)) (lf 17114816731)) (node (node (lf 7084274890716363292816) (lf 1144040762276560998) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557138605) (lf 135800692539428) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612375) (lf 122052099571726) (lf 140202699612375) (lf 140202699612375)) (lf 3260685)))) (node (node (node (node (lf 548883) (lf 3391773) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 1116979578671136798) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228243487) (lf 135801498239024) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695200) (lf 7231862351899992031258) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 9961593105863866925062) (lf 3260753) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 102266259734690) (lf 8412490002516081475612) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535120453641) (lf 630578723212591112) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056427) (lf 7231916400593078714404) (lf 2056427) (lf 2056427))) (node (node (lf 101715631349897) (lf 107212853870620) (lf 101715631349897) (lf 101715631349897)) (node (lf 483379) (lf 8412724220483030745172) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 999873890375827464) (lf 14832804051) (lf 14832804051)) (node (lf 8121131061) (lf 891820483728162884) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882882575) (lf 878307492533633076) (lf 52228882882575) (lf 52228882882575)) (node (lf 1531963) (lf 16576544782) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 1071933685718958092) (lf 14967070931) (lf 14967070931)) (lf 115457138711704186634747966))) (node (node (node (lf 1006706695) (lf 3408169) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682631049378) (lf 1144008873016803372) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 70922862567473) (lf 1112510067393658948) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778806341) (lf 846761400931418138) (lf 6778806341) (lf 6778806341))) (node (node (lf 1237139) (lf 3293533) (lf 1237139) (lf 1237139)) (node (lf 12685025453) (lf 9298185919634883772444) (lf 12685025453) (lf 12685025453)) (node (lf 12175328519692063621130) (lf 7305604282303086018568) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8523735143) (lf 8117459195324550135844) (lf 8523735143) (lf 8523735143))) (node (node (lf 120409073901723) (lf 139651064135806) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622757) (lf 693629117391912968) (lf 12416622757) (lf 12416622757)) (node (lf 12618104419007622332438) (lf 5903651734897633214476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443416757) (lf 8191345269503022563398) (lf 16443416757) (lf 16443416757))) (node (node (lf 1318945) (lf 963877535526600768) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 999897533902471194) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839366271999406669852) (lf 846766893925957646) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658083937))) (node (node (node (lf 9740205152082650513412) (lf 3473719) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8486285992611741450374) (lf 1008916277358231624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1597507) (lf 120952453726259) (lf 1597507) (lf 1597507)) (node (lf 13208400242012120989734) (lf 8781650062872800903194) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1677910035) (lf 3195245) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 9298113868637915480104) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 6936714436824497684488) (lf 1695823) (lf 1695823)) (node (lf 8657952849) (lf 7305793455477668479024) (lf 8657952849) (lf 8657952849))) (node (node (lf 51131384569869) (lf 878296495940796446) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023609) (lf 74775381041160) (lf 2023609) (lf 2023609)) (node (lf 15101255833) (lf 8781370831999322030092) (lf 15101255833) (lf 15101255833)) (lf 16712114361)) (node (node (lf 106113677910161) (lf 1135024766928781398) (lf 106113677910161) (lf 106113677910161)) (node (lf 95509714830349899919622172) (lf 1071955128343183392) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690034719) (lf 1071960072789655566) (lf 53332690034719) (lf 53332690034719)) (lf 3326211))) (node (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 11879653543) (lf 1135043455203901560) (lf 11879653543) (lf 11879653543)) (node (lf 1026937276964839618) (lf 1071978769118249054) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369576617) (lf 846764699466301472) (lf 15369576617) (lf 15369576617))) (node (node (lf 31338296188937) (lf 3449251) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783085) (lf 9150593972437638709312) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 7305757404690416893960) (lf 6510223433) (lf 6510223433)) (node (lf 2056437) (lf 999895882890199088) (lf 2056437) (lf 2056437))) (node (node (lf 121506840682637) (lf 1135014319756378152) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543145) (lf 1071933684510515212) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 8117450174931155845132) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2072701)) (node (node (lf 8265006124671624741008) (lf 711654512695427100) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139101174472877) (lf 90168544387108) (lf 139101174472877) (lf 139101174472877)) (node (lf 8265145767599913156766) (lf 120954869743630) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 900812294115098664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 103362079621180) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 8191093043734633545754) (lf 15101321377) (lf 15101321377))) (node (node (lf 97316510998665) (lf 3490133) (lf 97316510998665) (lf 97316510998665)) (node (lf 128655344124066) (lf 9297996768450533867548) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490512069) (lf 792708304429236232) (lf 13490512069) (lf 13490512069)) (node (lf 8389484645) (lf 792723702961012772) (lf 8389484645) (lf 8389484645))) (node (node (lf 1269787) (lf 107213927612460) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 9298276022413756923988) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 8781641045777941495816) (lf 14295916741) (lf 14295916741)) (node (lf 7852564565) (lf 999906875724660804) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282395) (lf 1026927929504596020) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665754) (lf 16576937998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119067) (lf 891797393312530446) (lf 16846119067) (lf 16846119067)) (lf 140203773386943))) (node (node (node (lf 4764852231) (lf 3408175) (lf 4764852231) (lf 4764852231)) (node (lf 6912548903) (lf 1008905282241953844) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421857) (lf 107760730431556) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 882790197950447642) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161240211) (lf 3277151) (lf 14161240211) (lf 14161240211)) (node (lf 12684992653) (lf 9372080982320913285148) (lf 12684992653) (lf 12684992653)) (node (lf 1925325) (lf 8781343808202534502408) (lf 1925325) (lf 1925325)) (node (lf 69826438324271) (lf 999889283538616356) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 981886983818403986) (lf 1135014318682636312) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16443154597) (lf 806241099449761800) (lf 16443154597) (lf 16443154597)) (node (lf 14967038151) (lf 8117261023746805940236) (lf 14967038151) (lf 14967038151)) (node (lf 974951) (lf 999907977518104646) (lf 974951) (lf 974951))) (node (node (lf 53328528793625) (lf 1116999922857476160) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 98416626499610) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218709) (lf 990882084149297166) (lf 139103322218709) (lf 139103322218709)) (lf 70926889590881))) (node (node (node (lf 110511187370119) (lf 3391803) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786647049) (lf 1008922874427998292) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 135804584968272) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 738678305187987488) (lf 16040911015) (lf 16040911015))) (node (node (lf 5838725143) (lf 3441009) (lf 5838725143) (lf 5838725143)) (node (lf 16040583343) (lf 9297969755648862617644) (lf 16040583343) (lf 16040583343)) (node (lf 5436465167) (lf 8117306057544056471560) (lf 5436465167) (lf 5436465167)) (node (lf 1056817) (lf 882802292578353200) (lf 1056817) (lf 1056817))) (node (node (lf 103914654638235) (lf 1008913529518686238) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564839) (lf 1112473779751305228) (lf 1564839) (lf 1564839)) (node (lf 15101239497) (lf 8117306059743079727116) (lf 15101239497) (lf 15101239497)) (lf 8523833451)) (node (node (lf 106113677893785) (lf 1117015865977405536) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187757) (lf 882795691481915428) (lf 106115557187757) (lf 106115557187757)) (node (lf 52232909938719) (lf 1071964470836232206) (lf 52232909938719) (lf 52232909938719)) (lf 3383707))) (node (node (node (lf 9887652997285959254020) (lf 3227975) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879653541) (lf 9371846792941266337816) (lf 11879653541) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 135805658988654) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 126459139653800) (lf 891800692518862880) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1261038684137005064) (lf 3187075) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 106114751766697) (lf 9298276011418640646208) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933395) (lf 846751505326768136) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 8781532987974186729532) (lf 2056439) (lf 2056439))) (node (node (lf 14832607389) (lf 878307491996762156) (lf 14832607389) (lf 14832607389)) (node (lf 8120639529) (lf 76974404296716) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 891789697402585100) (lf 6376104027) (lf 6376104027)) (lf 8389566557)) (node (node (lf 6644080675) (lf 954848892573876252) (lf 6644080675) (lf 6644080675)) (node (lf 139100905971869) (lf 1112497971423395888) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371950412022486253726) (lf 6051252716781923729434) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326223))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 810734804009386014) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 990888681219186736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329681) (lf 720660608143589402) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 94568470151309) (lf 3244363) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416589993) (lf 9297870667660967264284) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 6936606350433440595976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909419) (lf 87969520812064) (lf 909419) (lf 909419))) (node (node (lf 10805780631) (lf 3441021) (lf 10805780631) (lf 10805780631)) (node (lf 864788446912544936) (lf 9371909869724328706120) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 882780302345797640) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 999902477678149692) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165851) (lf 1135014320024813612) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622837) (lf 98417028366350) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 1071933684510752780) (lf 6376087579) (lf 6376087579)) (lf 139105000128732))) (node (node (node (lf 872488965) (lf 3391779) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 900814493138354220) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 103362683920444) (lf 12819226783) (lf 12819226783)) (node (lf 7181475939) (lf 792718202181648410) (lf 7181475939) (lf 7181475939))) (node (node (lf 96766755176584) (lf 3473751) (lf 96766755176584) (lf 96766755176584)) (node (lf 4094042157) (lf 8486457122796149047324) (lf 4094042157) (lf 4094042157)) (node (lf 1646789) (lf 990866690986328072) (lf 1646789) (lf 1646789)) (node (lf 1024045) (lf 846766898489557028) (lf 1024045) (lf 1024045))) (node (node (lf 50029859659795) (lf 116561319952468) (lf 50029859659795) (lf 50029859659795)) (node (lf 11363464596172608782372) (lf 9372081032898448162936) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1745093) (lf 720652908340822028) (lf 1745093) (lf 1745093)) (node (lf 16712114389) (lf 8781650085962545086532) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592731) (lf 900827140340645946) (lf 122608365592731) (lf 122608365592731)) (node (lf 16845873339) (lf 846775146571595802) (lf 16845873339) (lf 16845873339)) (node (lf 68725718605909) (lf 792721498568917006) (lf 68725718605909) (lf 68725718605909)) (lf 9408965512754617893054))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 11342766215) (lf 1026922979286351930) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 135802974240838) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443547845) (lf 990876586591518746) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295670941) (lf 3359079) (lf 14295670941) (lf 14295670941)) (node (lf 846773498580074636) (lf 8412490003615593103390) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925315) (lf 7231844327605877866504) (lf 1925315) (lf 1925315)) (node (lf 1076488969238724782) (lf 990882086565675044) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 51129505521691) (lf 900827138327379996) (lf 51129505521691) (lf 51129505521691)) (node (lf 516119) (lf 74774777298952) (lf 516119) (lf 516119)) (node (lf 9076798001593970114710) (lf 6493974566855176880140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 1071978764487606352) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207516225564) (lf 1135017070347386952) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860061) (lf 891811143248035872) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265136760400524181660) (lf 96762392346638) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8658034785))) (node (node (node (lf 900803498022609030) (lf 3309885) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10920724715757726105608) (lf 1026943870007279712) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940565910847266882) (lf 8590590003) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15504023753) (lf 7305703374689027883040) (lf 15504023753) (lf 15504023753))) (node (node (lf 14429642899) (lf 3473779) (lf 14429642899) (lf 14429642899)) (node (lf 3288719405) (lf 8265096202707324796972) (lf 3288719405) (lf 3288719405)) (node (lf 6375989263) (lf 7305703361494888349704) (lf 6375989263) (lf 6375989263)) (node (lf 1007733) (lf 999895880608383024) (lf 1007733) (lf 1007733))) (node (node (lf 103914386186381) (lf 878300894658461736) (lf 103914386186381) (lf 103914386186381)) (node (lf 2023575) (lf 1112492471449255948) (lf 2023575) (lf 2023575)) (node (lf 16711950537) (lf 792710508821479436) (lf 16711950537) (lf 16711950537)) (lf 16980599003)) (node (node (lf 123705863905425) (lf 1144039662764933220) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100906021045) (lf 90165322604580) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 1071965570347876366) (lf 140202833862871) (lf 140202833862871)) (lf 3178765)))) (node (node (node (node (lf 286727) (lf 3277083) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 954849992085504030) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228341807) (lf 96765613596720) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 720660611364814874) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 112161730035853) (lf 3178833) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550791341) (lf 9297915703657241051164) (lf 12550791341) (lf 12550791341)) (node (lf 1646665) (lf 8117197971152999383048) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 999887086797176864) (lf 16846282987) (lf 16846282987))) (node (node (lf 12416393353) (lf 3441023) (lf 12416393353) (lf 12416393353)) (node (lf 864788446778294416) (lf 9371972920119112007752) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1531287651155091538) (lf 8781541966586139164680) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8389599349) (lf 990895280705208380) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044242358287) (lf 1116999921649516590) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622825) (lf 5369126926) (lf 16711622825) (lf 16711622825)) (node (lf 14832853203) (lf 990868892426141708) (lf 14832853203) (lf 14832853203)) (lf 139104597278908))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 810742502202319010) (lf 1026915282704957484) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 35738356260897) (lf 107764152664132) (lf 35738356260897) (lf 35738356260897)) (node (lf 15504007331) (lf 846761397710192666) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 3195229) (lf 1204243) (lf 1204243)) (node (lf 3020201997) (lf 9150593952646429409308) (lf 3020201997) (lf 3020201997)) (node (lf 745551) (lf 5903651732698609958920) (lf 745551) (lf 745551)) (node (lf 7449960551) (lf 8781532974780047196196) (lf 7449960551) (lf 7449960551))) (node (node (lf 85232590957989897410068490) (lf 126456924602470) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11363716799950764785700) (lf 1112466082901360648) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1761367) (lf 999876089398542348) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 999907975236288582) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581619609754) (lf 1144021520219095098) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 16845856923) (lf 135800021450778) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057693) (lf 1071944679626637326) (lf 68725987057693) (lf 68725987057693)) (lf 8658083961))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419399) (lf 1116998270368809024) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305052832) (lf 1112519963132674118) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1099004218327990436) (lf 8191345245313766752282) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 116560313417874) (lf 3506535) (lf 116560313417874) (lf 116560313417874)) (node (lf 11142328850567662002214) (lf 9298023796645367906344) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13758931085) (lf 8191075019440519381000) (lf 13758931085) (lf 13758931085)) (node (lf 1056879) (lf 7231970450385677025328) (lf 1056879) (lf 1056879))) (node (node (lf 33537319477261) (lf 1116999920441557020) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564857) (lf 1071931485487259656) (lf 1564857) (lf 1564857)) (node (lf 14430150809) (lf 720652911562194956) (lf 14430150809) (lf 14430150809)) (node (lf 1693419988264583224) (lf 999920072146010204) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 88521357598865) (lf 1135023667417153620) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570810909) (lf 135800424103968) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976408625308) (lf 882808885621522446) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162371))) (node (node (node (lf 106507) (lf 3195205) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 1144037460319125600) (lf 92919941079177) (lf 92919941079177)) (node (lf 954875284611965122) (lf 999920075568562268) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15503794345) (lf 846764696245076000) (lf 15503794345) (lf 15503794345))) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477609) (lf 9371846805035894243374) (lf 4362477609) (lf 4362477609)) (node (lf 16040845519) (lf 8781442887394336833544) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 8781641067768174051376) (lf 811091) (lf 811091))) (node (node (lf 12684894365) (lf 1008913530189774888) (lf 12684894365) (lf 12684894365)) (node (lf 3825639465) (lf 135799081926668) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227720) (lf 8781496932788888633356) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 17114816699)) (node (node (lf 8264866511433774596240) (lf 1135043458626453624) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557138589) (lf 990890335318802468) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699612319) (lf 130849266335758) (lf 140202699612319) (lf 140202699612319)) (lf 3293453)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1134993977180651550) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 1112496872717058108) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450596896) (lf 7305649328194964455450) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 9961593105864873598986) (lf 3342673) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128654538801314) (lf 9297933718055750565916) (lf 128654538801314) (lf 128654538801314)) (node (lf 44535120437257) (lf 693629111150690312) (lf 44535120437257) (lf 44535120437257)) (node (lf 876645) (lf 792723699739787300) (lf 876645) (lf 876645))) (node (node (lf 10805780617) (lf 86871082819614) (lf 10805780617) (lf 10805780617)) (node (lf 417827) (lf 9150593983432754987092) (lf 417827) (lf 417827)) (node (lf 14295916741) (lf 1071931485487497224) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 8117459212916736180292) (lf 8389566565) (lf 8389566565))) (node (node (lf 52231030431759) (lf 900827139937992756) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638710399003) (lf 130853897093134) (lf 34638710399003) (lf 34638710399003)) (node (lf 16846151899) (lf 720660604922314766) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634616894))) (node (node (node (lf 4764803079) (lf 3424553) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682631073957) (lf 900815592649981998) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 70922862567457) (lf 999906881429028932) (lf 70922862567457) (lf 70922862567457)) (node (lf 6778806309) (lf 882790194729222170) (lf 6778806309) (lf 6778806309))) (node (node (lf 1269907) (lf 3342685) (lf 1269907) (lf 1269907)) (node (lf 11879686285) (lf 9298194926834138529820) (lf 11879686285) (lf 11879686285)) (node (lf 1695949) (lf 693629114774667272) (lf 1695949) (lf 1695949)) (node (lf 7449927727) (lf 8191246171619522560036) (lf 7449927727) (lf 7449927727))) (node (node (lf 837756402579759250) (lf 878287699444989976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16443187381) (lf 806232303356608520) (lf 16443187381) (lf 16443187381)) (node (lf 12618104422856248573974) (lf 6936669403027247153164) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298276040562678857908) (lf 8781641079862801956934) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022470681) (lf 1008913531800387648) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026797) (lf 1071955127940530202) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861148) (lf 882795691481792526) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658083905))) (node (node (node (lf 9740205152083657170950) (lf 3506487) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1384489) (lf 1026930675867746376) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 120958292295760) (lf 565315) (lf 565315)) (node (lf 16040911075) (lf 1071941382300352538) (lf 16040911075) (lf 16040911075))) (node (node (lf 2080579607) (lf 3244397) (lf 2080579607) (lf 2080579607)) (node (lf 131403519221927) (lf 9298167911833444024360) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 7231862342004387381256) (lf 5436465223) (lf 5436465223)) (node (lf 8657952817) (lf 882802289357127728) (lf 8657952817) (lf 8657952817))) (node (node (lf 10478164998020239958042) (lf 878307491057238046) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564851) (lf 74775381598216) (lf 1564851) (lf 1564851)) (node (lf 16711868617) (lf 720652914783420428) (lf 16711868617) (lf 16711868617)) (lf 2039993)) (node (node (lf 123705863954577) (lf 1144031966183538774) (lf 123705863954577) (lf 123705863954577)) (node (lf 95509714816837451367415836) (lf 135800424497184) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701911) (lf 103362683437070) (lf 69825498701911) (lf 69825498701911)) (lf 3416479))) (node (node (node (lf 1206980094170578948) (lf 3342661) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11342766217) (lf 6346382606463792283672) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 130850474541107) (lf 1630279) (lf 1630279)) (node (lf 16711753897) (lf 882793493264105504) (lf 16711753897) (lf 16711753897))) (node (node (lf 1261025489527685128) (lf 3473785) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106114751783081) (lf 9298167925027583557696) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 846751502105542664) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007267) (lf 1071953476928258096) (lf 2007267) (lf 2007267))) (node (node (lf 121508719763613) (lf 1144021519011135528) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543129) (lf 1071955127001006092) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 8191237151226128269324) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8658067549)) (node (node (lf 8265006124671490523280) (lf 774704907478728732) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139101174472861) (lf 135800692932644) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194654) (lf 1071978764487606286) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 1008898685172187176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 135802303152188) (lf 17114341567) (lf 17114341567)) (node (lf 15101304993) (lf 8781388854094412939290) (lf 15101304993) (lf 15101304993))) (node (node (lf 97317584773261) (lf 3539285) (lf 97317584773261) (lf 97317584773261)) (node (lf 1417261) (lf 9298023790048298139676) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 846751500762988552) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181475885) (lf 7231970443788607258660) (lf 7181475885) (lf 7181475885))) (node (node (lf 17044376608787) (lf 107214061830190) (lf 17044376608787) (lf 17044376608787)) (node (lf 1466531) (lf 9298185957018279116896) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 990866693402886152) (lf 14832804037) (lf 14832804037)) (node (lf 7852564533) (lf 1071964470836330564) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606352326811) (lf 1116999922052169780) (lf 122606352326811) (lf 122606352326811)) (node (lf 11585104751532957909018) (lf 720660606197432346) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675162) (lf 84667764260878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1148555360443678942))) (node (node (node (lf 4765048839) (lf 3440943) (lf 4765048839) (lf 4765048839)) (node (lf 3154436131) (lf 1135006071808557108) (lf 3154436131) (lf 3154436131)) (node (lf 106115691323553) (lf 135802840416324) (lf 106115691323553) (lf 106115691323553)) (node (lf 64328208785445) (lf 891797393983979546) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10537345171) (lf 3318163) (lf 10537345171) (lf 10537345171)) (node (lf 103915728511141) (lf 7084324430306089467934) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695939) (lf 693629117995892744) (lf 1695939) (lf 1695939)) (node (lf 140203773485287) (lf 1071946878650286116) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 981886983952621714) (lf 1144021517937393688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9002857885867424759972) (lf 846775145363636232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 8191048000041778364428) (lf 14967038103) (lf 14967038103)) (node (lf 974935) (lf 1071965571556163654) (lf 974935) (lf 974935))) (node (node (lf 53330676293663) (lf 1135014321366990912) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504349) (lf 84670986248218) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 999889283538255886) (lf 123709890928797) (lf 123709890928797)) (lf 70926889590849))) (node (node (node (lf 92919001391241) (lf 3440955) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 1026937272937513044) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728707) (lf 130849266335795) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 8117306070738196004896) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 1071961176731410598) (lf 7084387488397454164012) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989319) (lf 8191093033839028895752) (lf 6375989319) (lf 6375989319)) (node (lf 663601) (lf 891809488611885104) (lf 663601) (lf 663601))) (node (node (lf 121506840682651) (lf 1116999920575774750) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564823) (lf 806232303625043980) (lf 1564823) (lf 1564823)) (node (lf 16711950549) (lf 8191093036038052151308) (lf 16711950549) (lf 16711950549)) (lf 8523833403)) (node (node (lf 106113677893777) (lf 1135030264486920288) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557187741) (lf 882803944261713956) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364418591) (lf 107760730013710) (lf 69825364418591) (lf 69825364418591)) (lf 3178761))) (node (node (node (lf 95118293082253) (lf 3375433) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716168319113) (lf 6346391615862070296604) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 630578715562180616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117019166727536808) (lf 891800695740088352) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10805780631) (lf 3219847) (lf 10805780631) (lf 10805780631)) (node (lf 97318390276241) (lf 9372062987713613070400) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107619411) (lf 7305793433487435923464) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 882808889648119868) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730829) (lf 900827139401121836) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120639513) (lf 98415686975500) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 8781541968785162420236) (lf 6241869907) (lf 6241869907)) (lf 8389369917)) (node (node (lf 10699552943005363372067) (lf 1008892088102420508) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139100905906333) (lf 96762392371248) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 6493974574551758274586) (lf 1843297) (lf 1843297)) (lf 3375385))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 286725) (lf 286725)) (node (lf 1859747) (lf 837756401773658142) (lf 1859747) (lf 1859747)) (node (lf 1564735) (lf 990888683031461936) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 8117288053041151606810) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112160656195725) (lf 3260747) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879653513) (lf 9371657643955939688476) (lf 11879653513) (lf 11879653513)) (node (lf 8486430125394151096454) (lf 7231754255613330292744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876643) (lf 8191345248612301635616) (lf 876643) (lf 876643))) (node (node (lf 10805780617) (lf 3359103) (lf 10805780617) (lf 10805780617)) (node (lf 797232803100295312) (lf 9298167929425630068808) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 51132995625029) (lf 891787498379329544) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 1071960072789819452) (lf 1859763) (lf 1859763))) (node (node (lf 18144022421519) (lf 900827139535339566) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526441) (lf 90163376324622) (lf 12953526441) (lf 12953526441)) (node (lf 6107586587) (lf 76974404534284) (lf 6107586587) (lf 6107586587)) (lf 139105000128700))) (node (node (node (lf 2483101701) (lf 3457315) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 954857688666898476) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 135802303545404) (lf 17114325167) (lf 17114325167)) (node (lf 7181492323) (lf 8781442897289941483546) (lf 7181492323) (lf 7181492323))) (node (node (lf 96767761850508) (lf 3490135) (lf 96767761850508) (lf 96767761850508)) (node (lf 3288702989) (lf 8265105201110486532124) (lf 3288702989) (lf 3288702989)) (node (lf 13490495625) (lf 999873890375286792) (lf 13490495625) (lf 13490495625)) (node (lf 8389435437) (lf 882795692287361060) (lf 8389435437) (lf 8389435437))) (node (node (lf 85232590831888008332066826) (lf 117660831580246) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 98417029079072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2007253) (lf 738667307118739468) (lf 2007253) (lf 2007253)) (node (lf 16712114357) (lf 999906878006476868) (lf 16712114357) (lf 16712114357))) (node (node (lf 855771900802187414) (lf 1008913531397734458) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 138001394393243) (lf 882803943590625306) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 882793492458504206) (lf 51133398294557) (lf 51133398294557)) (lf 70927023841401))) (node (node (node (lf 13356032135) (lf 3473717) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 1135009370343440442) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 990900781685899334) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16443547813) (lf 999883785980477466) (lf 16443547813) (lf 16443547813))) (node (node (lf 98966516727954) (lf 3408231) (lf 98966516727954) (lf 98966516727954)) (node (lf 1433647) (lf 9297933719155262193694) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 7305631303900850290696) (lf 1925339) (lf 1925339)) (node (lf 1144045712696787118) (lf 8781650068370359042084) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 33537051025421) (lf 954870333855924252) (lf 33537051025421) (lf 33537051025421)) (node (lf 319511) (lf 135798813491208) (lf 319511) (lf 319511)) (node (lf 15101255893) (lf 6936696424625011425292) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 122054381387856) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516209176) (lf 1144024269602144328) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221977645) (lf 87966299349024) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344028) (lf 990888681219162126) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658034753))) (node (node (node (lf 900812294115631238) (lf 3350935) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 10920724719606218145800) (lf 1035951069262037088) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953868501719538221060) (lf 12013535312) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023721) (lf 792721500716531744) (lf 15504023721) (lf 15504023721))) (node (node (lf 10671546503) (lf 3506547) (lf 10671546503) (lf 10671546503)) (node (lf 3288719401) (lf 9298113870836938735660) (lf 3288719401) (lf 3288719401)) (node (lf 7449731087) (lf 792708306576998408) (lf 7449731087) (lf 7449731087)) (node (lf 958547) (lf 1071953475720052784) (lf 958547) (lf 958547))) (node (node (lf 121506572230797) (lf 878307491728326696) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076653869361316282518) (lf 76971183071244) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 7231970430594467725324) (lf 15101141145) (lf 15101141145)) (lf 16980598971)) (node (node (lf 123708011454617) (lf 1117019164512288870) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399599773) (lf 98417297195044) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025162911) (lf 108860241657870) (lf 123710025162911) (lf 123710025162911)) (lf 3195149)))) (node (node (node (node (lf 548871) (lf 3293467) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 963857191340261406) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 98418102894640) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 6493992588950267789338) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 9961448981879698046982) (lf 3211601) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12550774947) (lf 7822194192156302082076) (lf 12550774947) (lf 12550774947)) (node (lf 44535120453701) (lf 8190984947447971807240) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958123) (lf 1071944680835235872) (lf 1958123) (lf 1958123))) (node (node (lf 1253513) (lf 3539327) (lf 1253513) (lf 1253513)) (node (lf 1466419) (lf 9371981927318366765128) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304900) (lf 891787501600555016) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121131109) (lf 999902479959965756) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636696870927) (lf 1135014320159031342) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622809) (lf 12013142030) (lf 16711622809) (lf 16711622809)) (node (lf 16846135515) (lf 8781650055176219508748) (lf 16846135515) (lf 16846135515)) (lf 2089087))) (node (node (node (lf 4630814725) (lf 3309861) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284316102818) (lf 1116987275252531244) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738222010401) (lf 107760126132292) (lf 35738222010401) (lf 35738222010401)) (node (lf 8634112179769926238370) (lf 8117414153830718210074) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1812127763) (lf 3244381) (lf 1812127763) (lf 1812127763)) (node (lf 4094009357) (lf 9298167905236374257692) (lf 4094009357) (lf 4094009357)) (node (lf 876623) (lf 6051225685288554807304) (lf 876623) (lf 876623)) (node (lf 8523735147) (lf 882795695508586532) (lf 8523735147) (lf 8523735147))) (node (node (lf 102815008792731) (lf 136352529252472) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 693629112828510216) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470535) (lf 1071933684510212108) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547861) (lf 1071965570347958342) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581619609750) (lf 900827140743299136) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9224227824150620029082) (lf 990890334647713818) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 87969520418830) (lf 68725718556701) (lf 68725718556701)) (lf 70927023808609))) (node (node (node (lf 9740061028098481635332) (lf 3408183) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503581351) (lf 1135012668878323776) (lf 15503581351) (lf 15503581351)) (node (lf 869299194036617376) (lf 108863664685126) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 8781641055673546145818) (lf 1892455) (lf 1892455))) (node (node (lf 116560313417880) (lf 3539303) (lf 116560313417880) (lf 116560313417880)) (node (lf 11879702695) (lf 9371846801737359360040) (lf 11879702695) (lf 11879702695)) (node (lf 14832738445) (lf 8781370829800298774536) (lf 14832738445) (lf 14832738445)) (node (lf 909393) (lf 846773492338098224) (lf 909393) (lf 909393))) (node (node (lf 51129505521677) (lf 1135014318951071772) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515687) (lf 1071931486091722760) (lf 1515687) (lf 1515687)) (node (lf 15101255881) (lf 8117288045344570212364) (lf 15101255881) (lf 15101255881)) (node (lf 1693423836756623416) (lf 1071977666184069212) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 106113677910169) (lf 1144030866671910996) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570745373) (lf 1112510064977739808) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 891816085010481166) (lf 1826911) (lf 1826911)) (lf 3195139))) (node (node (node (lf 122891) (lf 3227973) (lf 122891) (lf 122891)) (node (lf 11342766245) (lf 1117018061578109028) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649893058) (lf 120958292590684) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16711983305) (lf 8117414157129253093408) (lf 16711983305) (lf 16711983305))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 11215908654132681343016) (lf 9371846808334429126708) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 130856783569094) (lf 792708309798223880) (lf 130856783569094) (lf 130856783569094)) (node (lf 111830139851395718072385586) (lf 990888683635441712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832378013) (lf 1026927928699289640) (lf 14832378013) (lf 14832378013)) (node (lf 3825639449) (lf 990890333708189708) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 846753704350023692) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16846119099)) (node (node (lf 8265006124671624773784) (lf 1144050657881211000) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472885) (lf 1112510065246175268) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 8590589966) (lf 140202699579551) (lf 140202699579551)) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1144001176435408926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 103359462211635) (lf 12953575611) (lf 12953575611)) (node (lf 15101321437) (lf 738675006653104154) (lf 15101321437) (lf 15101321437))) (node (node (lf 81605370723245044522893318) (lf 3375445) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 128655344124076) (lf 9371729701549977747484) (lf 128655344124076) (lf 128655344124076)) (node (lf 1477224663142137864) (lf 720650709317566472) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1024107) (lf 8117360116132747804708) (lf 1024107) (lf 1024107))) (node (node (lf 12416458905) (lf 107212988088350) (lf 12416458905) (lf 12416458905)) (node (lf 417811) (lf 9298167936022699835476) (lf 417811) (lf 417811)) (node (lf 1745107) (lf 74775381278728) (lf 1745107) (lf 1745107)) (node (lf 8389566549) (lf 891820486949388356) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572614550798358) (lf 954870335466537012) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 67624059232283) (lf 135805658841102) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967070875) (lf 738675003700232206) (lf 14967070875) (lf 14967070875)) (lf 140204578824415))) (node (node (node (lf 1543626759) (lf 3457321) (lf 1543626759) (lf 1543626759)) (node (lf 2751782947) (lf 837768496401563700) (lf 2751782947) (lf 2751782947)) (node (lf 70922862469153) (lf 107760730013747) (lf 70922862469153) (lf 70922862469153)) (node (lf 7852564549) (lf 8117450182627737239578) (lf 7852564549) (lf 7852564549))) (node (node (lf 1728659) (lf 3162463) (lf 1728659) (lf 1728659)) (node (lf 12684992677) (lf 9371981903129110954012) (lf 12684992677) (lf 12684992677)) (node (lf 1679555) (lf 8117261021547782684680) (lf 1679555) (lf 1679555)) (node (lf 8523735087) (lf 891802894763343908) (lf 8523735087) (lf 8523735087))) (node (node (lf 981871590655615122) (lf 878307490654584856) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058213) (lf 1112477078017802248) (lf 12685058213) (lf 12685058213)) (node (lf 14967038163) (lf 7231817308207136849932) (lf 14967038163) (lf 14967038163)) (node (lf 991351) (lf 990900778263347270) (lf 991351) (lf 991351))) (node (node (lf 53328528793629) (lf 1026927930309902400) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738222026781) (lf 1112519960179884058) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 891802890870751246) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023611969))) (node (node (node (lf 9740205152083657170948) (lf 3522871) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 22542605918217) (lf 1135017066924834888) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 135804450734160) (lf 581699) (lf 581699)) (node (lf 15504007367) (lf 6493992592248802672672) (lf 15504007367) (lf 15504007367))) (node (node (lf 5838675991) (lf 3309933) (lf 5838675991) (lf 5838675991)) (node (lf 131404458762415) (lf 6862999537914772619308) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376005711) (lf 7305649318299359805448) (lf 6376005711) (lf 6376005711)) (node (lf 7449747505) (lf 8117450194722365145136) (lf 7449747505) (lf 7449747505))) (node (node (lf 10805813403) (lf 900827138461597726) (lf 10805813403) (lf 10805813403)) (node (lf 1466535) (lf 135798813884424) (lf 1466535) (lf 1466535)) (node (lf 14430052505) (lf 7231862344203410636812) (lf 14430052505) (lf 14430052505)) (lf 2056315)) (node (node (lf 123708011454623) (lf 1026943873429831776) (lf 123708011454623) (lf 123708011454623)) (node (lf 95509714830349899516968988) (lf 806241101328810020) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690001951) (lf 107757508788238) (lf 53332690001951) (lf 53332690001951)) (lf 3514795))) (node (node (node (lf 1206988890263601156) (lf 3162439) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716705222821) (lf 9297861658262689251352) (lf 101716705222821) (lf 101716705222821)) (node (lf 56630687899719) (lf 130853897240686) (lf 56630687899719) (lf 56630687899719)) (node (lf 136354878750920) (lf 8117450185926272122912) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1261038684137005078) (lf 3506553) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 97318524493969) (lf 9371954901322555981888) (lf 97318524493969) (lf 97318524493969)) (node (lf 5839167571) (lf 8117414143935113560072) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 882808886426894396) (lf 2007251) (lf 2007251))) (node (node (lf 12684861581) (lf 878300894926897196) (lf 12684861581) (lf 12684861581)) (node (lf 8120705081) (lf 1071933685114978316) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 8781532961585907662860) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 8658067517)) (node (node (lf 1335331) (lf 864776900026302492) (lf 1335331) (lf 1335331)) (node (lf 103915996946589) (lf 882803945067020336) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161129118) (lf 122054381387790) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 1134999474738790440) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 990895284127760444) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095008) (lf 738675009874329626) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 97317584773257) (lf 3359063) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941055082509) (lf 8412616103305648078876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646791) (lf 882780298318823432) (lf 1646791) (lf 1646791)) (node (lf 8389484589) (lf 7305757420083579682852) (lf 8389484589) (lf 8389484589))) (node (node (lf 32437673631771) (lf 107214464483380) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466515) (lf 9298276029010826690656) (lf 1466515) (lf 1466515)) (node (lf 16443482325) (lf 8781650052977196253192) (lf 16443482325) (lf 16443482325)) (node (lf 7852433461) (lf 107760730112068) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326807) (lf 1135014320561684532) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819341499) (lf 806232304564568090) (lf 12819341499) (lf 12819341499)) (node (lf 1810525) (lf 1071941381091704846) (lf 1810525) (lf 1810525)) (lf 1148555360443678910))) (node (node (node (lf 10134560903) (lf 3522863) (lf 10134560903) (lf 10134560903)) (node (lf 6912598055) (lf 864793392700719162) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 108857020432435) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789637) (lf 8191246166121964421146) (lf 15369789637) (lf 15369789637))) (node (node (lf 12147957907) (lf 3342687) (lf 12147957907) (lf 12147957907)) (node (lf 97318390243469) (lf 7379472335485979164702) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794255) (lf 6051252706886319079432) (lf 1794255) (lf 1794255)) (node (lf 140203773452463) (lf 90168544067620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 878288799225069596) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 882803942382665736) (lf 516153) (lf 516153)) (node (lf 14430036119) (lf 8781343810401557757964) (lf 14430036119) (lf 14430036119)) (node (lf 2040055) (lf 999920069864292432) (lf 2040055) (lf 2040055))) (node (node (lf 53328528777241) (lf 1144021520621748288) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860085) (lf 806234503990509600) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 1071946878649925646) (lf 139103322218653) (lf 139103322218653)) (lf 8658067553))) (node (node (node (lf 110511187435657) (lf 3506491) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339370061833) (lf 1135023663994601556) (lf 31339370061833) (lf 31339370061833)) (node (lf 1859779) (lf 130853897093200) (lf 1859779) (lf 1859779)) (node (lf 131407143297191) (lf 8781388857392947822624) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10671562903) (lf 3359091) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 9297996777246626889772) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 8781388844198808289288) (lf 7449731143) (lf 7449731143)) (node (lf 8657707057) (lf 8191246178216592326704) (lf 8657707057) (lf 8657707057))) (node (node (lf 10537361549) (lf 1135014319085289502) (lf 10537361549) (lf 10537361549)) (node (lf 2023615) (lf 1112477078286237708) (lf 2023615) (lf 2023615)) (node (lf 15101239449) (lf 738667313292935180) (lf 15101239449) (lf 15101239449)) (lf 8255266875)) (node (node (lf 123705863938193) (lf 1144037463741677664) (lf 123705863938193) (lf 123705863938193)) (node (lf 139101174472891) (lf 882795694904606756) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 108857020432398) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211529))) (node (node (node (lf 112710479126669) (lf 3457353) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416524453) (lf 7084261378811794538524) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768159698950) (lf 5682227753418909384712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136354878521512) (lf 990879885126402080) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 10268893321) (lf 3375485) (lf 10268893321) (lf 10268893321)) (node (lf 106114751766673) (lf 9372081002112122585152) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 882780299124572168) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 891816085681651772) (lf 2023603) (lf 2023603))) (node (node (lf 8117414157133615939724) (lf 954870334929666092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526453) (lf 76974404853772) (lf 12953526453) (lf 12953526453)) (node (lf 8255152219) (lf 891789700623810572) (lf 8255152219) (lf 8255152219)) (lf 114852675792889672658288700)) (node (node (lf 11208532131) (lf 1026906486611935260) (lf 11208532131) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 98418102501424) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051153) (lf 6936696432321592819738) (lf 53332690051153) (lf 53332690051153)) (lf 3408153))))) (node (node (node (node (node (lf 90119) (lf 3195163) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 864777999537930270) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 1112510066051481648) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329633) (lf 8191075029336124031002) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 112161729937549) (lf 3293515) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416524425) (lf 7822176177757792567324) (lf 12416524425) (lf 12416524425)) (node (lf 8486466154191170060422) (lf 7305541231908302716936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007723) (lf 990879887542419488) (lf 1007723) (lf 1007723))) (node (node (lf 12416458905) (lf 3383707) (lf 12416458905) (lf 12416458905)) (node (lf 864788446912544912) (lf 9371954905720602493000) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 64327672045637) (lf 8117459179931387346952) (lf 64327672045637) (lf 64327672045637)) (node (lf 1728691) (lf 103362683600956) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121423) (lf 954870335063883822) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526425) (lf 90167939727374) (lf 12953526425) (lf 12953526425)) (node (lf 8255135771) (lf 8191345237617185357836) (lf 8255135771) (lf 8255135771)) (lf 139104999932092))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 963864887921655852) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 891820490371940420) (lf 17114325151) (lf 17114325151)) (node (lf 7181459491) (lf 792718205402873882) (lf 7181459491) (lf 7181459491))) (node (node (lf 96767761850504) (lf 3539287) (lf 96767761850504) (lf 96767761850504)) (node (lf 33538124849165) (lf 9371909845535072895004) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490495625) (lf 1071931485486956552) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441198141484) (lf 8117450188125295378468) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 85232590957989897477251082) (lf 123158389719136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11363716799950966136882) (lf 630578718045208584) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 891789696731037708) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 1071964472044535876) (lf 16980549861) (lf 16980549861))) (node (node (lf 999887088878043286) (lf 1116999922454822970) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12819325083) (lf 891811142845382682) (lf 12819325083) (lf 12819325083)) (node (lf 68725987057749) (lf 891800691847462926) (lf 68725987057749) (lf 68725987057749)) (lf 8658083965))) (node (node (node (lf 891803995751907463) (lf 3506485) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 11745419427) (lf 900825488254632000) (lf 11745419427) (lf 11745419427)) (node (lf 869299194305118384) (lf 999907980940656710) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 1071941381092147226) (lf 15369543845) (lf 15369543845))) (node (node (lf 116558702772370) (lf 3424615) (lf 116558702772370) (lf 116558702772370)) (node (lf 61026184060943) (lf 8265006123018195828766) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053962173398220994) (lf 720650712538939400) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1144045712428351662) (lf 999889285820432420) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51129237069837) (lf 963877533110681628) (lf 51129237069837) (lf 51129237069837)) (node (lf 93696104730989123072213014) (lf 990890333439754248) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150857) (lf 7231844329804901122060) (lf 14430150857) (lf 14430150857)) (node (lf 1693423836756623476) (lf 130850474541136) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 88521357631633) (lf 1008922877850550356) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723839311925) (lf 98417028759584) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811278492) (lf 1071953475719790606) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926620958785))) (node (node (node (lf 900812294652502150) (lf 3547567) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 10920724719606218129416) (lf 1117015862554853472) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 11953940559313576148996) (lf 8590909520) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999689) (lf 792721503937757216) (lf 16711999689) (lf 16711999689))) (node (node (lf 14429708439) (lf 3539315) (lf 14429708439) (lf 14429708439)) (node (lf 35737416605737) (lf 9298167914032467279916) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 8117360100739585015816) (lf 14966972615) (lf 14966972615)) (node (lf 1007735) (lf 96765613834288) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730843) (lf 900827139132686376) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515577) (lf 98415686582284) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 846753701128798220) (lf 16711950489) (lf 16711950489)) (lf 17114816747)) (node (node (lf 123708011454609) (lf 1135033563021803622) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100906021021) (lf 90167940087844) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 120952453726222) (lf 140202833862815) (lf 140202833862815)) (lf 3244301)))) (node (node (node (node (lf 286739) (lf 3326235) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1008893187614048286) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 96765614153776) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 6936714446720102334490) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 9961593097067773902854) (lf 3244369) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15772115117) (lf 8264916049926136627228) (lf 15772115117) (lf 15772115117)) (node (lf 40136939708425) (lf 8781280757807751200776) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925347) (lf 6936768495413189017636) (lf 1925347) (lf 1925347))) (node (node (lf 1515673) (lf 107212585435160) (lf 1515673) (lf 1515673)) (node (lf 434227) (lf 9372081006510169096264) (lf 434227) (lf 434227)) (node (lf 1531287651155091524) (lf 990866690986868744) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8121131093) (lf 1071960073998024764) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915343) (lf 878304193998700596) (lf 52228882915343) (lf 52228882915343)) (node (lf 9150449853405299277976) (lf 7986610190) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853147) (lf 999876091680899084) (lf 14832853147) (lf 14832853147)) (lf 70927023726687))) (node (node (node (lf 1105927) (lf 3375401) (lf 1105927) (lf 1105927)) (node (lf 1026919682362613922) (lf 1135001673762045996) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 35738221944865) (lf 135802840023108) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876069) (lf 8781496940485470027802) (lf 1876069) (lf 1876069))) (node (node (lf 5570256915) (lf 3277149) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 9371954881531346681884) (lf 11879686309) (lf 11879686309)) (node (lf 876635) (lf 6936669400828223897608) (lf 876635) (lf 876635)) (node (lf 7449960495) (lf 891802891542118436) (lf 7449960495) (lf 7449960495))) (node (node (lf 120409073885339) (lf 138551552508028) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685090997) (lf 806229004821676040) (lf 12685090997) (lf 12685090997)) (node (lf 12618104422856248672278) (lf 76974403993612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 108860241739846) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552459926) (lf 954870336271843392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 1112510064575086618) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 792723697592205326) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023808577))) (node (node (node (lf 9740205143286557491204) (lf 3424567) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503515783) (lf 954873081829687368) (lf 15503515783) (lf 15503515783)) (node (lf 869298094524989600) (lf 135802974634054) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13208400242012121219110) (lf 990876589007536154) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 8265096200508301541416) (lf 12819243183) (lf 12819243183)) (node (lf 120960037978252) (lf 720650715760164872) (lf 120960037978252) (lf 120960037978252)) (node (lf 909361) (lf 846773495559323696) (lf 909361) (lf 909361))) (node (node (lf 51131384602653) (lf 1144021518205829148) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515671) (lf 1112519958971924488) (lf 1515671) (lf 1515671)) (node (lf 16711950551) (lf 8191075021639542636556) (lf 16711950551) (lf 16711950551)) (node (lf 2040053) (lf 1071978765695696990) (lf 2040053) (lf 2040053))) (node (node (lf 123705863954585) (lf 1008923977362178134) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714830349899919687708) (lf 999897534305124384) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332690034775) (lf 103359462211598) (lf 53332690034775) (lf 53332690034775)) (lf 3252619))) (node (node (node (lf 221195) (lf 3260741) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 1135032460087623780) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276696404162) (lf 135804451029084) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16711983273) (lf 8781496943784004911136) (lf 16711983273) (lf 16711983273))) (node (node (lf 18143619768329) (lf 3424633) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526761) (lf 9371846811632964010042) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510223439) (lf 7231970428395444469768) (lf 6510223439) (lf 6510223439)) (node (lf 2023669) (lf 8781650074967428808752) (lf 2023669) (lf 2023669))) (node (node (lf 103914654638221) (lf 1116999921246863400) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639541) (lf 1112510063635562508) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 882782498147827724) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9372081034554964132026)) (node (node (lf 8265006124671624773776) (lf 1144052856904466556) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557073053) (lf 90168543830052) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194702) (lf 1071977664975962126) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 774711504548495400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 103366106153020) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 8117306067439661121562) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 88520417976457) (lf 3391829) (lf 88520417976457) (lf 88520417976457)) (node (lf 128655344107682) (lf 9297969746852769595420) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490512069) (lf 738665108095483912) (lf 13490512069) (lf 13490512069)) (node (lf 876589) (lf 8191147092427720228900) (lf 876589) (lf 876589))) (node (node (lf 12416393353) (lf 107213659177000) (lf 12416393353) (lf 12416393353)) (node (lf 1482931) (lf 9298185950421209350228) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 8191345235418162102280) (lf 14832804051) (lf 14832804051)) (node (lf 8389566517) (lf 990899676335702084) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615255) (lf 1008913530995081268) (lf 88521357615255) (lf 88521357615255)) (node (lf 11585104751533025091634) (lf 12013535246) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14698569883) (lf 882790193923571726) (lf 14698569883) (lf 14698569883)) (lf 140204578693311))) (node (node (node (lf 2617368583) (lf 3506473) (lf 2617368583) (lf 2617368583)) (node (lf 3154452519) (lf 864790094165835828) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421873) (lf 107764153057348) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852564517) (lf 8781532969282489057306) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (node (lf 11611185293) (lf 9298275991627431346204) (lf 11611185293) (lf 11611185293)) (node (lf 1794253) (lf 8191047997842755108872) (lf 1794253) (lf 1794253)) (node (lf 61030076833839) (lf 990882084149657636) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 981886983952629915) (lf 1116999920173121560) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16443220149) (lf 1112479277041090568) (lf 16443220149) (lf 16443220149)) (node (lf 14430134471) (lf 693631313797922828) (lf 14430134471) (lf 14430134471)) (node (lf 1040503) (lf 8781650087062056714310) (lf 1040503) (lf 1040503))) (node (node (lf 35736342749209) (lf 1035935129564659776) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 84670985691162) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 90165322481678) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658067577))) (node (node (node (lf 84122371432583) (lf 3359035) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663433) (lf 1144024266179592264) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 122057803939920) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 6936714450018637217824) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080563219) (lf 3285391) (lf 2080563219) (lf 2080563219)) (node (lf 16040452263) (lf 7084360466799689891884) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 738665111048454152) (lf 7449747535) (lf 7449747535)) (node (lf 1056849) (lf 8781532981377116962864) (lf 1056849) (lf 1056849))) (node (node (lf 88521223397517) (lf 963877533244899358) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466519) (lf 806229005090111500) (lf 1466519) (lf 1466519)) (node (lf 16711868569) (lf 738667310071709708) (lf 16711868569) (lf 16711868569)) (lf 8389615675)) (node (node (lf 88521223381137) (lf 1035951072684589152) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557187765) (lf 846775147242684452) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 990899676335603726) (lf 69825498701855) (lf 69825498701855)) (lf 3547567))) (node (node (node (lf 1206988891270258698) (lf 3211591) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318121808009) (lf 9298023787849274884120) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821735768226848834) (lf 130850474614894) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136354878750888) (lf 882793496485330976) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1261038683667218440) (lf 3539321) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106114751783057) (lf 9298185939426093072448) (lf 106114751783057) (lf 106114751783057)) (node (lf 6107603027) (lf 8781496930589865377800) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 8117450201319434911804) (lf 2007219) (lf 2007219))) (node (node (lf 14832345229) (lf 878304193461829676) (lf 14832345229) (lf 14832345229)) (node (lf 3825541145) (lf 1112519959240359948) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 882782501369053196) (lf 1794139) (lf 1794139)) (lf 70926889361469)) (node (node (lf 2617548835) (lf 900805697045331996) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 891811144321777712) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918370892693662) (lf 130850474541070) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 837764098355052588) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325087) (lf 103362683437107) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 7231916395095520575514) (lf 1859683) (lf 1859683))) (node (node (lf 792721505079361672) (lf 3408215) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288703013) (lf 9371846795140289593372) (lf 3288703013) (lf 3288703013)) (node (lf 13490512009) (lf 891787497707782152) (lf 13490512009) (lf 13490512009)) (node (lf 1024101) (lf 846766895268331556) (lf 1024101) (lf 1024101))) (node (node (lf 50029859676187) (lf 107215269789760) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482805) (lf 9372063005305799114848) (lf 1482805) (lf 1482805)) (node (lf 1810645) (lf 999873892657643528) (lf 1810645) (lf 1810645)) (node (lf 16980582645) (lf 8781641078763290329156) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365609119) (lf 1144021519816441908) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559963) (lf 720660610760835098) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555817045) (lf 84670985486350) (lf 53332555817045) (lf 53332555817045)) (lf 1148555360443547838))) (node (node (node (lf 11208302727) (lf 3309873) (lf 11208302727) (lf 11208302727)) (node (lf 11342766243) (lf 900822189719748666) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 108863664291910) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789605) (lf 8781541976481743814682) (lf 15369789605) (lf 15369789605))) (node (node (lf 12147990681) (lf 3490145) (lf 12147990681) (lf 12147990681)) (node (lf 103915728511117) (lf 7895981169550786134046) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925327) (lf 6493974564656153624584) (lf 1925327) (lf 1925327)) (node (lf 1144045712696983758) (lf 8191345250811324891172) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 18143888236557) (lf 878300893853155356) (lf 18143888236557) (lf 18143888236557)) (node (lf 466983) (lf 891811141637423112) (lf 466983) (lf 466983)) (node (lf 122609976631495) (lf 693631317019148300) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 1071977664975962192) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293657) (lf 1008916280780783688) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064438813) (lf 1112479278651703328) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 90168543707150) (lf 139103053717661) (lf 139103053717661)) (lf 8658067521))) (node (node (node (lf 110512261177481) (lf 3522875) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920724719606218145828) (lf 1008923973939626070) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1613893) (lf 130849870561360) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 738678308409212960) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10268893319) (lf 3391859) (lf 10268893319) (lf 10268893319)) (node (lf 26941189365801) (lf 9298023798844391161900) (lf 26941189365801) (lf 26941189365801)) (node (lf 5302181903) (lf 738665114269679624) (lf 5302181903) (lf 5302181903)) (node (lf 1657395038999150640) (lf 891809491833110576) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 12684861595) (lf 1144021518340046878) (lf 12684861595) (lf 12684861595)) (node (lf 1368215) (lf 1112479277309526028) (lf 1368215) (lf 1368215)) (node (lf 16711852233) (lf 7231916387398939181068) (lf 16711852233) (lf 16711852233)) (lf 17114833147)) (node (node (lf 123708011454621) (lf 1117018065000661092) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665325) (lf 1112496871106445348) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664121374) (lf 990900775847247886) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227913))) (node (node (node (lf 112711552868493) (lf 3162443) (lf 112711552868493) (lf 112711552868493)) (node (lf 11342749833) (lf 7895918118056491204636) (lf 11342749833) (lf 11342749833)) (node (lf 127008023060679) (lf 5903588682303826657288) (lf 127008023060679) (lf 127008023060679)) (node (lf 136354744303784) (lf 999887084515360800) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 1253527) (lf 3391869) (lf 1253527) (lf 1253527)) (node (lf 106114751733905) (lf 8412670170690432434248) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134419) (lf 8117450172732132589576) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 891816088902877244) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 1026927928967725100) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 135799082319884) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 990868890010124300) (lf 6241869851) (lf 6241869851)) (lf 139105067049149)) (node (node (lf 1351843) (lf 1134992877669023772) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401697948) (lf 96765009854512) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329693) (lf 7231844337501482516506) (lf 70925010329693) (lf 70925010329693)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p37690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x361c0a48d3a9c9705140a88e4a8ed31da43cf4e059fc21b1269cce05029605040a78d389c0b38140a881491a6138166a681451c0943de3bd8a4ca1eb18342d943ad86320eb2879c7750ef637c2878c31f019143be3488708a0df051c8378e2aa1db04140f550eb8bf6431e0b490c6a1d30adc873c1ff052d231e47888c6a1cb1a3414a50e383de07ac1c38446a1c30cc4115508f8c2a423a86fcf0121bb1dcc78348df91be1bb2835d06b1535436e0ae80b3019543662188e82a1af050469b50d58e52432a869c7290d161e1202ac457094e405a029c0550002014a0e2c7e9103e0712450c8f1114143460ff822ea19f1a44866c68f0e1140de2c490369043219441050cb8d161a2438450c9885e070a863c10903d543161be84449fcf115c252846c912f3f9c44b50c38b123ff42fa50c1803a131a85fc0ed018d42f62ca8136a177081414c50b98f3217d285bc6f30dfe1e227dec4c91f7942d622e8708a1671a3485650b18b124222857c01b018942b615b8fbea15707fc14850a983fe08aa853c5c30b8e14a481f50a58bfe16ca851c31f043942861c28446a13f0cc4064509d802e41c284dc4c50531426628185b4a10f07fc84350978b2a04ea3f6c8650fd9425615b808a903f235c40f501b8d1a0a6480d8294a12723ec45550918d1a1b12847c51f0b8542363468299003e131a845cfa30b65422634684c6a10f0adc11550858d1a3efa841c617099a05c42c485f50b86171c3ca90818e521e1283fc14f0b6541e622b84cb20f141f606c889ca0f71c9c33b50798c8e11b283bc0b30f1541d628f80c6a0e70e44838c68d053141be059906d8b2a04d2835cadf00f62932834c1710109419e0118074a0cb1d0c39f85f8a0c712dc25990618e861cfc2f7505f896a12cc24f8fb0a0bb12e4259905b8cae1b0a7bbc4b509663dda82cc02300a1415e1d08136a0ab031c1f580c89017235c405501b83fe0b0a46ac1ff0459201646788d511f222ec40287eb2035414e08490518a46031a827c523209b02cc063504b863a0c6c01050498cae12642424f77893a3dda41fc8bb107d404e0159012a08f41141398364a08b0a1c0858066a02f132480b4f5184723d42821c8bb11a917de265808a8be717dc25e85f2a08312fc26285f09fc31cfc2108fe08f3f1cfc3cf503f8eca1e1281ec4a508dd40ee28f85c88fdf1fbc47c87daa0730d3c1a581aea06f185c2e34889911212c281ac86b111940ce015903180ea13cc817c7ed10ca224a816c41b088d40ae018902980ea1f9c02887df91d21f7a468c8fb11a10e66188811d0731409e1888398a04b0d3c1a581a4920b241c48250238b06063c092502186b6113280fc1df089540768088074a03701cc0018124a0331fc4435c8fb10d5405e28d846aa02b3da43f1501380e61194808c7ed10ca21ca807c87911d21fca806c7391ea1402e086806290af241c42b4fe39fc60c9a804c5f90c393fde7fb83269fd33fa419350078226018a802c5390be1400e08981ec9fff14443844ff98e6a0dbc7fc4f7b82120312212c4250d85227639a870f1ebe1d2c7ff889c9093097c1a38f7b105d1f5e3eb8848864f0c3c19350019202225a6a4cd491a8e12346a54fff920e23aa3e9c7d310b20e5a41ac8db106923be47888ee9ffb1d7c3c248f3906a236c4794ffb86f21cd41878711041a3fe63a583251fef210c4764ff5884e06920d5c51f0195069e0d3835b03553fce0e08ff18fca3fbe47d881c9fdb106c2264feb9146232646d88c89fd33f8c07a4fe792021ff246ec7fb01e91f663ec88dd0dd93f967e287fa9fc71ff4421c90110853f863b5879e90971f644258346906723c441948c3920e230a7efc0f5068e3dec3fd4f7f9efe3d7a7eec70306c91ffe41a88db0ffd3f6e3af87089fb319641b24fd78e7e10943cf87a10e060b4c1b24fd589523f4e08980669fa3123459f48018456192a3eac7d510013f3e66b848d19a53f3618c873f0ed61c2219dc31706753f2e0868066872f0c441cb4fc9895201927e3c8c3120e20ba7e2c90711393f0e3af879c990b3224642848d190d3f0630d810902da07ca7dfc1ff05251e2e2c781348f0f1e2c3788786889f1ca43c4444b889e0d2c2254fbd82da3eee29385c29f73066c7dbc0b302693ed620d879e9f6705a40424fb18a72120a7d7c8d310db23a443645338e7614ca7d6c4cd02ee0212242c45909093eae26580869f530af40434fa785a21b0a3e7c0750fce1f3c43684669f4b1fa47d1c8d7115d3e86229863908cd3e7e2298639005a119a7cec10501893e6e438882d917620b27ccc5910e113e5e1cf819902653e561638f889f2716542634f9184a63d8e0148f6300e93e3e3bd86a680eb01ac03a4f8d805a09642478f8b806601427c4c06d01213e1e14280649f0b0e2c1444f83870e11327c0c52f1eff1bb444f8f7d9202237a43ac8f910e93dee483884a9ef3007c00b8f778cae12127bac03901213dce13f80649ee3109c3af8f5c9edf1f8c7b6c8f90fdd3dae08083649ed323e44024f67900e23ec3f84f6591aa22ec3f54f6384323d863f3882b91d220aa45fc8c1117d3d7e27a852e9ebb1cfc2f3879e817702ec0104f5b8e8209141b24f5988421dac1d64f57899611b235ec73f0d7a093432f4f558d6608f41654f53850609c41b24f518c42193a3a3c7350e8d) (ReplayFast.packedGroup 6 0x3c1478190b90c2e16247de8ef5005601d40f784e31e06162430b84e51e0a15040bf84df1dfa13440b687e31eda44fc6798031011a0b1432b905d0d8640dc86985c28a831504824d10f1d9915060f784d102da305c60d8dcf09ca137c2718f051dfa3c0c30b858911be17c482485410fce21b47a9865720f640dc2e284c90a063bd4015846508d2122c3178678a0f7239c38f907a91f713248a241ef83de430c0f788ff2172419c89f8cf283df07bc3f18f6d11f63c146e7817f0126023c16280391dfa448e346905b89d2416a876ccf3214f00c404741ef82da305c60d81ef20923c1c36586d91e0a3b3485c906719e60274142913521da04440f28101214d43b604e81e92282018286ac2a520cd412682490c39d9a0a948338cf300ea00ac02a8ef4a09323ec78290b920ce412467950b985360aac8918e9e820f03ec083836483df186c0f750a786ca0b4c184505f89d2120a0f7d10f03dd408e31f86530c5907be6e7816d11fe3b3460b8c1b204638ac3c58015003602dc82f809d03d607bc088843b06ca241c1698250a0bf05b48118e2b0f16163c09b801d003623fc76687e31eda33cc0188f89058a417c3469117098e0abc2648e9f1dea2384247905d1df9417e25990a6a04723fc76687e32046412604e90eca04721d47b68c17183633cc018808f1f12063c1628f030b1213ac2f890231dfa195c29f905d0d8640dc86a85c2a07b00c47c450238b1217c42958479091e3eec77a42518cb20942809c27f00cd3fe61638f749f63063c46d8f5f8012023a7a8c6570909241e137828106c9240614d82ab054a3a7c76681ff222e23fe78288fb8d963c1a47cc0310fc63db47c448f188aa213a474c4e70b124012424c0231091239e27590c291cb01ac809480580de20123e7c02b0f9d238e3888ff891c3114c89d48df89d642e246dc06f2045230639c8f508f27139c7d846518e721942327c7390c9d1196229846488d3114c234446388a6118a233c45308cd0e6e188839a8a5f1cec297474d8e763d7a39ac7350e991d2639a87488e971cd43a545318e7614c239bc7370f251e4639b879088fb115423e412b80de04aa094c06f0251049e037812688ef115423b447b88aa11ea092c06f0249024e036809286570c3c1954323861e0c8a192c30f06490ca61878328811b01b4046409580da0252047c06d011d11e622a847880e701ac039407780d601da03cc06b00f1220e020905e90cf13a4824485f90ce217a41ec8671079200e433880290cb23c4441482591e220923e8c8650fa1203e432880e8ff321943fc485391f6214a009c8fb002520a647d8828914b2304452489991822262409c8c1102507ee46d81fa90fb236c43e48bb9202237a3e6c9010f9922d648088fe90b3240442c48119202204240ac9071029218e45d886290f323a443c484f91f2213a3e5c8f90f95221e47c88b48ddb239c376488591ca1bb2441c8e10dd9220647186ec89632214258487f910612c2429c8810961214644384b0909f21fc258434790a60d1a426c851068d20964278346904721341a341fb904a07ea3e6c82303f5004e3e680128fa31f4400947cb8f96004a7bac4df00da3dd27e1c45720793ed639f8fc29ef31cfc7da448988b21222240c45909011e6e39f879a8f471cfc3d1479d8e7e1e72280c45b0a0111ae22b846a8f431cfc3d0465f8e82197a243c459090d120e22c84828c5b1174316447188ae11c2236c45708d93d5e2748f788a871d0c2a148d788ae3d5a45cc8d711710a3600d828d0271459e1578fbea2cb01040829163893e018a8b0c365020e0cc4062515f90d61f728aec2af0459456e32a8708a2b309e411651578c363eea8aac4e9098d162e2c6858aa02f116424b9016a2a706640cb8364a2a30a14030514f9836305c14d822b045a1cbc31f914d87561c227ddc4c91f75446604e849f2231452e2739004a29312cc25e85c2a28f18f43218708a28b115c28d8470a287115c2519016a24f04148935141888644ba89fc09d227b12a488c4091807201b422a87dd0fe221dc0278051011e024423c80d5082208dc424513b80560aac31c87cea2731d9414b513780da1f743f8804f011e03b40bf81eaa25f00f4897513588760b5418451338a3615b2044c09b099a05c41598088a263027488c5069812e41a2897c03f06c9449e89380c6a25b12a46794849a0b2013c1bb8848a2570d1c42788f110760b2a894c4eb0b12185c2f85127802a01827e3cfc704bd41a62669068a24b123c679512383fe445a3f0c8650fc1448629580ed0ad9447e22b9016a23b056c3c5511b858a0a4a88cc113050a01a288bc68d05a20a4a88ac4ab22271dec2d9511180664162887c6d91e0d3df61a386ed1efa2132886c27d06c9442e1be80c4888b11141be9109870e0312883c37f0189162e2c58708a20b206c0e151038952018a880c17d13e543fe1438364a1af43fc0a590d6a1ff352c0a28e0290ab0d1c433885488df115c237480791f6201a87ed0fd0292053c70150fd9cfa050472150bb870a11127f7c68f217522ae7f788aa9cdb19fc33e86290cbd38b638f87849ad31b6436d8f2e9a6738b46a28d33028635a2716ce6d027e05347164e6d9cda051c6fe50fb8fba1f9647d87e4a1f310d43b98a4c9eb33bdc3b98efa9c970c647ac48af915e235c4374d3b9c96)) (q (ReplayFast.packedGroup 6 0x487e01c84df030204fc90ec08f1ede01ca908cd670072137c0818e6b027a4874908515d83fe457290ed0ed223d486e28b8500a1db43b46b352119dea00ac03987e31eda484404750eda1da486624e8efca42f00c402751f5a3ea01ca876c48b09be00e4876907b0fe21f9443584a31dea00ac470846700ea3a7c317829b054a3b3490ac1ff22b141ee0818e6b23be023c0bf818120f543b6876912ca4271a347c950ed827a137c0818e6b00923ef43f18f6d21da48460c081611c55483e14982970482107416d520d8bfe16ba905c6570cf1482632d8486a40f0a7403a520589d2139c7828f03058e47fa316c2050c59480e8f98f74a4030b3414951ff89c6063c049421f8166031410f8020a3fb031439880c6a3f7105c22351f98a3e03328fbc37f067547d68088466a3e71fc43f28074a3e3031406391ef8e620cea8f6c47b058a47ae32686c2a3d3140c23090a3a14603328f3c7ed111147963178466a3c7214c45b51e18b320eac09c51df8b12163c7818e2b239f138c8e751dd816a14028edc47b23b3403c7ba51d7a0ce43ec82c51d58b2e1c228e9c22d0036031a8e8c29d1f1a43ec83351cf831e023a7a8c4e91ea147367b78f74a397241c03051c991b638aa8e3c7f1238b1f9403b51c38fc601e23d1c4210ed61e8a426c8c910994706102829683df13940f744b1901612c28dfc5130a421c228dec4eb1fc13dae2bc85b0822304447b551bb8fda01ca8dcc48b200d46de43a8868a36b10741d651b399e623e47de51b18a4646228d7c48b230546b614f8e9f0d1a43a47df84c705b2164c1d651ab857a020a8d4c49b0082018a8d3c787145d46961b291a381c2039401051a190d241267b6808e9eef240477a845300da00c4013808305660adc7668e9f214e096431c87f10fe621ac42987df0d06013478280ed1eee021228cc80b0fea023a081c1031ace14648cf90489eef009c23484670a06123c0638efd002a3dda8cfc09b1c09467600a8062a337025c7d95199885207b28cbc2b3222d46567f086c8a32713ac12c80271f1a014477e848b0a72464632b8480a31f11b423585130e5a18f43844f9389d63e4a8c6c52308d5462e1628f88a31312942355187808200828c1c539090145fe3e485b2a2bf457c2335177818e1cbc11483810675420e2759082a2eb18e415b8e9ea28b123c232510f822601a286fc8a90b6142e604d88fea0df44bc0305023856e020a702c2b301052406265808491ff0acc7d54519820605a46b341ef80623e52081c1ef1e02040c4808dcf0a323c1485c84ad0956137c2718efd1e06066c715814700ee23fc8244901820607bc78085191e0a42e44808dcf09c601dc8bb8f029203040c0f78f011b9e146478284ad0956137c2718efd1e06443c766917711ff1fa47d187eb208642e486e86a70b6a140c31791831dea195c31c8e9f04f2127433c451989ca373a081c1ef1e0223fc85c85190206305c60d91748a3323fc08185191b9d040e47f81ef1e02240460b8c1b0206419c679810500ee04f40a38e2b1f6e02cc26285970b32031c06287310e1201d40148e9f11e3080481141039b9e23fc0f78f010fc61fa47b688751f4623c425786810d2a040c09e814720de38ac7818fb7016612f40998e0519e604140638503228a16ba702d03d058a3812081c6950d0212bc2d985b5020633cc89f9048871b12a42ba41038a060124018903d21da0b1486f86c50d86040c32b8efc820719342fd8c17183611ec23e848b0a5617542b5856d1e0619641c681030f320d9286fc4bd09d63c0c0c791851c55401645d88c491e31fac82187e31b9e23fc0f78f01120201ac478917f1dfa401442784531dea437c3538523230718bc24c846ea00b15dc2bc8f030c3240128bfc06b03de3c0447f87e311e221d43f590431202115401c884f0aee15e47818f070ee61b643538ecd0c5e18648c185f119e614ac142847922fe11f28c2c1551f6d460e01c87e310ea3db481e82c5230618642f85183982e306c295847908fa122c32686c30cea14d48c0c74f219523c627584e911e145fe326848b0cf145f636485f322f71934295847c91e33c0c77e857911e145e62bc8888a2ef04f48375175a0ce33cc03a8077005600a409e81471dea3a7c71584570332065c0599161007e45ce0fe8020921b0b148b3451982fe07bc7808071182e306c3f187e91eda3da47d190ed020a2434049808f058a00bc01c8efd0d1a406c22c84e907221464715814722a315fc093451982aa02cc09883ab018e031401084c70e62081426785190e1124360bf8f6d21da04147808c1718360274486813d028e38ac0cc81970166241c063806100d244bc221913b8ab207ca486c17f1eda43b404e81051ed201ac89d84af121a38ac0aa80b3018e140c78387730b6924361688127072241c400b915090bf217c48650b9854a42e476651718cb21b0a8b7c503018d45b625785b2a2d7055482650df83de437a324c6410c921c228b4c6610d8504060808906a28b17fc783513b82fe44ec715809d182e306c0cd8199032e3c0c4838579109e114c22a8ef51dfa010424d8064a2773da42bf913b0249242e412890aa2833da42bf812922770044427511b894e01a2869c27700c1430e88d8f74a0f73edc7155037887645027deccf30a83008c03941efa092373c0f784e509c6) (q (ReplayFast.packedGroup 6 0x3dfc78184e30312488c3f887f30fbe21e43fa881f0b06201c09388db015602b405786ed1172114c429875d254e3c0430085dd038614c420387d3113d4a9e081823b02ee49e47d646ed804e040c735848f08f6013c028823901da03c443584530476040c7358c151832214c23284670eba18942818719018e1bb40bb88551e02101c30081c29eff08ec0818f7f243338ac0ae92869eff373c94f8ef519e63dfc77e8539020639ac0c092a31e0215fc273845300da486424086571e0a139485387f10d06214a90ccf7f24314a968748e9ea547423c11d4f7f820639ac0c085cd0062009c229806d0476305460c848f09be429c3f887f3100e21ac3ef8879009e11e423d80ef211e3c042bf91b310a6119409380af0eba18942838f7ea11f16240bb908ea2ef02cc86d91770bed4a86114833aa4df0574937529f89464632939c52324e54a762ee852b09054a6e1638092a2eb45d411d52998082116424f87929f2b13947ca52978ee618342db50dd8bf643742db529586de1d22949c88711514a462e385c30e521d84384528f893a3d42946c459093a1e4a945c76b08421e72442c8bf1109453609d914d0bf14a2620f8138a50f021493cd279011529965288a5f08ea299293fc23b013249fc04352258312180491252858d1246fa941cf6b24464a063fc88b2a4ff0acc11d527d8d22131a93dc17f012549e615980a6a4ef137c93ac181214d49ce24b846aa4e3191c117526f899649b6159808aa4d7132c934c09924cf0acc04352658996146c251846aa4c712847a852618c2a170292fc17f1f6d497605981612421085618f8214a4b748a40768066a45309cc87f4117822e48a286fcf6921bd496623089b4a4af18542e152558d062222929c5031ed718047b5525182c2493e0598138a49b1f743f28540847708ec6e7524b8156003c0659249863e086a851c0ed0096428a923c22300414916323846ea487040c7358601030649040e080ab217d49060c185830249427e087909ea4730e9c09d45858b0a161c83dc50b11322212800c2391f8e23027dec4f50a5e142c800889e949f018c52780669acf2154453852f0e9a15ec2d8423b9ace040c735907b1e02053411d8efd093a49040398fbd005201040869238a483359c0818e6b20f63c040a6823b1dfa127422c8c1518321f8c3f48f6d110e207c7d1924100821e4c78184e3031218042bc92230bba177c04981c1038616c401b803508260dcc27a8855114e14c2920c7e324823db40818e6b20f608ec77e849d08b2305c60d8cf30062488c78184e70b2a14e43c98481002a01140219243099e131c32b8f0509ca023c0bf8691027617e41d3879ca487148c23786292486068c1b2810f01920e0c2b852438b2a449409d85f908423f341b2872f021e0322920cf691eda359c0818e6b20f63c040a6823b1dfa127422c8e2b0afe06040938125072200240479223011a139478182c51e0a42743c951b38afe060428c8124949f0a14052487b821644ba11dd1b31ace040c83d8c17183608ec011802b005233cc77a8e9f021a46c4291846f245612e400a8017018e03240be8331045244bc1d38296847746cc01c84df1ace040c735907b1e02053490f80731c561f8c3f38f6d10ea21b47ba808f244605fc0c281871e06165452780b31f6e043409d887b1dea08ec28180c308d218bc31c8e9f245609fc91fc017045d08ee08680b30092359c83d8f01020639ac0a680730fd620b460b8c151832306c064831f247e3a7c15586390436087411d825300ce01a41d380a5225e0b741b3884b105e099291fc103182e306c9158331074e44ba91ed0cb1f2521ee0868049182e305460c8c1b08be46c429184b308de0324397923d0a5611e423e823d092a191c43d833b06ce212a91ec5710bf219bc1c18421247744bc0335239a4563a7a8a6c3a707561e72527c1031cd6359c83d8f01243e38ac01c814d00e61f8c7b692231e06165426f808f030e06140bf8f750fce1f7c43a91b308aa305460c8cf3014202cc09d914d1dea123c527850311c945360598f030b2a305c60d852308de18f43219125229948de087923581fe0d92527c47908f6013c91a8a4ea367359c0818e6b20f63c040a6848b0072137c22a81031cd6305460c84a31dea00ac47280730fc61f9c2548f6d10ea1f7c67991b3011e488c23c847b009e06140c392358e9a08f4919c0f124632154453522f82fe023a912d22323bf0704876c81f0fe941ee6b390ed20f63bf491291df006233cc0818e6b245e04f409f92211c5548be6b390ed20f63bf491281031cd611648ef802f0f263c0c0c484e3006233cc01580730fc63db40498f511e0a0b1c766922d850a3f2a826c161209948ae031806704ee0292914c0fd06c9477e0158459020639ac60b8c1b23be147c0398075027a04fc1558e2b1d3e163c0598fb703fe04e406580c70042107c19880ff244f01141b251df820639ac3f18f6d24463c0c27391df0c2a14e424085f102fe023c27286571e09488e2719222a44b43b488f8ef4a447062404752218166484628f914f821a031a892c5350a0141ee87681031cd6359c60b8c1b2422447c77a802b243e38ac2c7907b0fe21f94435807505360aac15280b31d3e3b3409c81ff074e09e48a7822b045a116c198862f0042119c8979124a0f7484401c84df20f5) (ReplayFast.packedGroup 6 0x10c1b281ad021e46bc06391fd0caa1454384505da51a120c29e81ac9e0b373c11d928709963bd401392a51d3e18e423388691eda4a8c040813d020639ac2668f01096e050c7158fb702fe00c404690a7058a139482e8f04a54b020409e81031cd608ec94384cd1e0212dc0a18e2b1f6e05fc05984b9096a012415b902303fe3efc01082c5005e373c053808d203208ec15e8081027a040c7359287099a3c0425b81431c563edc0598139083e132c77a8027182e306c23384650c5e140c13c822d0466031c0fe838124694a8e040813d020639ac11d9287099a3c0425b81431c563edc0bf80b309963bd425c84b500923bf49518e9f0c7249f46e752a3856e07fc7df80210496039402352a190d611928c9cf5123254a1e0248081027a08ec0819286a4ff1fe4444527d804e137c24790a724c7406423352438e5e4a8290cc0b106c9481608780c6a393002c0284c15891e009c60a5103821a440a8d6c7650759464e3678f04a2eb3e6c10c4f8d84a60c12781c0150191306600b8292982b3e3431c915e90a3164c93e46ed84761a76265929e85c3410c42840af8b26131a040c23b020639ac6e786ed099a3c0434e82e10fe2201c8498081015e3c0c7b58503021a031c05580b3239102be04082e10fe221ac34e823b0dda132c77a84b7096a02bc71580b31f6e04e420f81a1021a242660b8c1b018e031428188831d3e0cc4897917306c9220e016863908d102be04082e10fe2424c43588070d3a373c3ae823b0dda132c77a8453099a3c04036857f024a02ac001810d1106031c77e850309be45d2040c2e10fea22e43f988790fe2424c403869d1b9e1d7411d86ed09963bd422984cd1e0201b40818e6b182a30640ae807d010238ac2bf8125024e000c00480ad015e0e4408691931e06138c3008f6b0bbe214c2d98507081e1d6c34186850ee622ec4848790a32721ac11d84cb1dea114c2668f01097201b460a8c190b9a220c77e84df10a61a1c8d682970916227e00b806285c308ec37684b7096a040c1708e2b02ba02cc7db8139083e227c0d6834f01ca0374010916383fe47c2882c03924090b8634e8dcf0eba08ec37684cd1e02040c73581192326227c78181a70c02488c8ff91630012026403f88db1d9a29ec7b482e12209481626f808ea327373c11d86ed0d3a01f444f9163820639ac7819223005e00e477e810d22c5431643c887e913f4314376869d1b9e1d7404784df113d4316376869d1b9e00e444fc8831df91a7611d86ed09963bd425b84b31b9e040c6798031113e1fc43f9886b21261f7c34e8e2b02ba02cc7db8139083e42fc245848f1dfa43140d680e521bb14f424150c5896e02cc11d815d02723edc20f81a1218942fe0138465217e013a862c23b099a3c0460b8c1b0a724a3424e804506ca043c3a980c70ae6140c86e4f778afa15ec013848f08f2013c06a91ac8d3b227c3fa881f0fe61f7c3f89093100e373c0818e6b19e61d7411d86ed099a3c042bf812707221a747bb8f0324a6490a7bbc23b0966431403f91931eee08ea34ec89f0fe2201c6e7875d04761bb42668f010afe049c1c881190fe61f7c84987f9020639ac67984cb1dea114c036807d0102431478181a709c6180450088890d3a16ca862c0310476132c77a8453096601b486288532327139426f8f051dfa14e424e9190a18b08ec2658ef509721a0c782829521d20b4474f91931d99227e6e78cf30eba429c26f8efd09ca3c14018808d058a4174376475d820639ac0c092051c551bb66e7823b020639ac94f8ef50dda1d74715815d0166227c780920524c648643f887f52126207c8628f030c023dac0e090bf8a0642fa862c75d1c56498c90c87f1212608ec0ae80850132022c05981031cd616547db81a324fe12bc34086831e0a3e4c0868933018e031428185b1037e43144a0527f90d6234414d845300da08ec42990951d3e00b431c86a70b4611a2931c4e509be138c7828efd1e0611649095219a40a08ec0ae808501323b340598c171836024c04782c7005e00e47828efd09d21a348f084590042131c10285970e1204348fe5205847605740818e6b02fe06247db85951e05227e376823b1b9e4a7c77a875d1c56057405981030b1e1e2c09c841f254606b41a780dd212a47c23aec04908a601b40818e6b0302227c78184e30b0648647808601240a1fc43fa880710a6207c46d81270382070c056875d080e0dcc07b87fb10ae0e5a902c1031cd6060444f8f0324323c04300858309c6488c01780090072490477e8807116e127c93f85dd1d9a14ac9028482a433227c781823b02ee48643f8880711b602ac908521984763eb404c8ecd020639ac44f8f03244647fc0178039058e3bf49318f04913f040c735818108a601b49518f010afe4a6477e803909be227c281808f23661fc4001886b212645d642984690d3216d244fc4df00724a8c780857f020639ac0c0811908a601b411d808f23661fc4055800f0006201c4148853024e0e4408680c9113e45d403d80c6a2eb0c7c93f91751d9946b6232846708f211ec28386211f0145d6340823b0d063c14874829709d63a7c00f91ad0c72086a44fc23b010e0434064831f113d3dfe2548068913f0a6c340823b22ea086c95246ed8476040c37692188fa711a4281924a8ddb373c036929f1dea33cc0818e6b0062)))) (q (q (ReplayFast.packedGroup 6 0x2dc0cb8134a74f0ae40b78082a74b0cd411553a3856a3efa9d0c26b03fa08aa9cfc14702494e767d28076a567134c959539b86de0ca29ccc311081a21529cbc3f10f0d4e560c48ad8a727061c8535391896e16648c7538f87420a52860c599074a4302983c4df260d47b601c8f6d10ea47b47c4538d8afe050c0925189899646229c5c14f0c024e262bc9112a70f009c2498464a70b00ac23250058c421a1c802900ca53b15e44438f6d0c02488c0c4802f25394c1e43a8f6d00724bd4047852b260d4e0e3f387df0fc63db4018808f267206e49b7538183fe0e8414b537f806611ea9bec2a500e946ee2d991bb11654dee05c8500a6f3116424b87928a1f4054039434181b21d3207cc5a70e2a143a079c0f9068203ca904c0452411489e0219226a6ef132c2355375884e04ea9b9cfb10fc54dc62c484e70bdd428617f90a0a6df124c01884d90fc61f9c7b687df1f12023c028933901a6104411b936d86ee3f7a9b5c1451f614da601884d9225b44b40275367821a15d29b2c033091e013a9b1c01b019123ce479874aa6c307fc11850d1a1a20b0a9afc4f50a15455622c9154a6bb00c426c90a70fde4ce29adc13f25bd46462749190a6b30bfc33f5357870e1122860d0c102714d5624984f2a6a70bf422553518192006c117534f89be4bd29a6c13d01994d2e26c84f2a693063c8535347854e01e24fbc9f713f211844fe534594a229642308a62a68705e406647498e1e1d229a0c5b90e521e0a99fc4cd02f6022a56ec6db0dae3b3a56dc64908e12b660188f0500a106ae18b831d03552b5e0b9840095ab2b5456f8ad907622b7256acad515b60ef456b4ad5876e0f1c56a533d8226028a99dce4b0d8920f6013915f2671037e41e88cc81b7037c06d8020a673124c013804ea66f0ae40405335805601d2999c4d91f114cc618b831d01954cbe16b82d906c918b631e86530c593ec67b48f6d09c63ec2996d01100f14cae3a1873d0add47d601591f481c7038c01046c98e821cfc3644e8f855a0aac747408d80620232994c423083e41c2993c4d901254c9678c818f1ba94a563889294a64700ac80e8464a643131425e931f8e821cfc35f531d807200c4671531b8062014298cc14500ed4c5e0218484a62b02c406247cf88a61f3a80cd0191ee94c4e7b68f74a6233d9c46d5219819a031c18b921888ff150c23f8574a61f1a0c26b884ea61b1a544275049806241243f1530b891618bc237530982b24b9a983c17f0be14c167af8124a60715fc2d953018af2135442952ff89b2429a2e5c03908f517162e284b70b954bf609f82a500ed04c6262813105314bee0a681c1103a206c974c7e51eda4ba403940e581ca037403152f98056464a97bc78f0bbd4bd601c8478915f22bc2da52f3820a10ec220844323e244bc05891caa5e3008c018903d011e4164027841101a60b7c11b8848a5df123448452ed82164bae19780c4a39702748e552e98002023a973c4b9096e0e8409c92e580360a5a971c03308f14b860a392df805601ca147c0150b1e05942638139051e022a96ec0b325b70e8409c470d8e1a1d1a96cc75f25af178c7bc46e581aa0db407a87fb0ffa3f14421852f0dca0c9a123c0212096091c1b247618ec21d8c26352d588261e42969c01704614b4625080411ea14b3e24684f2a59b114c24987cea5971a348b352c98ebe1e0a1d6c41507594b1e0ef83eb08914b1606980f4a4ff1d7c3cf50a58af24292800c06d031e160c93f808e9f431f9c3f2886d1f42400423352c38b1213ac26352c183fe191c8ac52bf80524af61558074a577000403952b9857a022a463c8c71142193c375852ea00300cc3ee8877009e014423d837720014ade3ef90be9eef00cc2bc8f76a56b20d44225289a5123eda959c033004e114c3ee8877111a013c23c84f301de18140de807311ca1f9c7de886d0e32119a958c4c50b854abe0bb808aa55b1654955c15d1f6d4aa68d0902f121146860119193829a01ca896c6ed09e53ee62c781389e0b41243ed4f018afe16c277ec1551f713bd639e86769d9b191c47d4e6ba092222a715c60b0302136460d84f29b9f1fe44494cf381363eca60dc88b1eda429a60bc181011d242630584f28ddb1f84449453f90f2223a11dcf6500e9040e2bf88528103306c60b81031cd608ec040813d1e0a33cc37684590082373c25984b7099a3c040a18e2b1f6e02cc8f080210272080c10283a71212120c0738365035a042c29f8e9fa3fa1c226e7c23b1e0a33cc040813d010a026476686ed0082464c484cf0522591d76271818901251bb611d8f0519e6020409e81031cd63bf46e7875d12123a7c3768ef5021a46842668f01028638ac05980c70a06220c43492a79eda44128d0cf0519e63bf48d086ed1dea04346e789091d3e00b43ae848b09be00e411d8081027a022c14d808f0fe220a443588830a0647a406392a584a64a8e00a8066a50f16540d651a19b9e00e426f89091d3e1d743768ef5005a46847d051af899646c2484c23b1e0a33cc040813d020639ac84a82b7204607fc25a84b9099a132c7df82971e023bd4162841d02863dd471587f1016621ac010803d00ae242282ec09923553c16040813d020639ac11d9287099a3c040a18e2b016647842658ef51e0a123c77e848b096e3edc09c841f0966305c60d905d008a) (ReplayFast.packedGroup 6 0x62e2108efb0316124c7834c1f8d86138c162903c8317062c78348239ede4d223e8c031226d1d66208823701a621220c5c4211df6009c0c5888d0fca21ac03a84670c5e0a6c47087588f9b02f4010418ba16a062a104c693109d062e0c582091ba5189e26a85fd09e508262108efb183e308c26c84f30d421364013938300e9062e2108efb107a009c23388730fc201441bb88691eda47d409e886d08a6307c61182091e1a135427985fd1e16374c0c5808f1c6205fc83b420988423bec013846710e61fb40038e7104125084785420988423bec41e802708ce21cc3f0805106ee47d44368869000e39c42298c1f1846162477e8e311ba6062e3f680751eda01ac26c903d011e104411b818b023e046c411887f0fa2082431387cc800f108477d8027000e35b4040849323a6119c8fa8869027a053409f8f6d1e1638c42c78fb702fe4bfc6e951d38102474c959940aa3a7108477d80810926001c6b690b50c5e009c446888f0fca21ac3ef807300ea4e1c99c8051027a0a6c107850301da094c8e98ea2a56742d42108efb0102124c0038d6d004e42c478684eb286e24242798f0b0bf616246e991591dfe4acc98387e50fb601cc0de9338a2b314e424e9190a16b00c46e950b189aa504a83dc03124451d6675181ff054a456476746998af216ca268c45b2169001e78386991e161334a1a86991e1613342108efb09a24d54446886b270e140c3118e31000e50ca311c4cd255e05dc059858f21b6031c2e4872b07020adc19d400788423bec2689355000e1a64446886b270e124c01384670e32222c4438453183e308c2c1818310a617742ef862309ea1d6483d44d18d323c2c26684d109aa134c26b8f0d1dfe42c478746998c161a640a18e31286e02cc34c813d08423bec249845326aa2234445888f000e21ac3ef9387217e16940178033109e3bfc94786831e1d1a662108efb0926009c2298c1f1846413c446888b111e424c43588750fbe119ca1b80070d3215e42bf8f771e1a38c477f928d02ba02cca0bc02f217d1a662d98699109d001e44787df111a21ac2108efb092601bc0038e3102ba02cc85f504fa86e13ca210c42109960204827849124e63bfa827c421287250bc718904f1ce2055ca0b504fa87250bc71880810842374c018904f0fb61f7c7b6888f244613cc4848f0d0bf650c478585951f75413e21094271d9e374c0189439285e38c482784cb009e0094751815d257141e62519078a09f1084076815d209d50e6040943789b2374aa17c421285e5056a0a8e70a85f50bc4458f6d24ea374aa1ac6052867423c786542fa85e020421084cb09e62b7404d8e710c0a182c786908f1e1550c60b281571e16182c738542f88423eac04082b315b950b68f687da8843020456e8d6d00461084a15807488430204a168eff0fc63db4a17848b0842502e3668f0ea7231b340404421984a3084274919110ce195c6e98539002a00bc26c8f89011e502c162817f1c6212fc3619391027610843b3879ea85f1f94446942d1dfe125c3668f0f2322374c29c84d91e1a405c27985fd1e1550b66b680230066509c76780810922134ca1580750fc61f9c3f288750fbe223423d92e32222013c279864d0a56094c07686cd1e1e128c2fd8c25184219f42b686790e42146c289863d1e161c242fe8f0d1ba613ac2c99306a8570a6c1559429a5823a8aa13c6db1e0d3e361628f8c8f2313643c84fa78d1a3e9aa12cf57222d508e22a857909b6213aa10d4151ada15040a38e31283f165477e541d89d64c1aa0dc49b08d5306e26c8c1b121150560b49414a83321a44398f6d0fc23e241728050a2eb45d423354179ce25056040919f15b9504e30284f2a5eb123c97a48bd8312138c300857911795046059813aa81f14e42b6540d89b22422a05cf0d27e6217e271808e8f23462c149475b853a01e2363c1cd26ad1b06207875b072e217c3c844bf8d8e12fc36053898bfa4c3c4549388a81302cc099517388b201148b954078a7617c2965c2d125951df63ab877c9a731c6c1934d339a7234caa02c5d50681500e2d4935ea80308f4359900ca7ff035407a53fd809609929fdc23704bd4fe638b8326a7ef0df49fac72b0675409e3ab9026a7e7374c0c78f0ca39706740cf91caa73f1364824d0490a8122d645a88eca57b00ac95e9011110540562bf939f202a01da9f8c50308d14fbe3ad8736a49b008c018924d00a14f9e9f38124a7db106422453eb87061c9419d51ed89be47b29f4c3f70b914f9e255808ea7cb0b1418453e38fbe01329f0c86d10fd4f7e4938020a05b0e2481653dd898a4b729edc003024922f645e85dca7b30fbc22553d787b2392a9ead2a324214f4e0a68076a7a305d4063432d865a09ec115417b82f64f02903c029240d4b6e2c792daa79f1e0438450578b1e059c82b53cd866a08ca9e5c3a102654b760af92dca7930cb413e822aa78f057404253c5a32a41c29a4c4e3269142c622c90b0a78705ec26682b901154f06160808aa77f14ac2ee518389ce460a9dec53926e1453629c8595002a45329ddc09d221d4ee61d38290a76f0e44874536da07a08dc018808f0046013c069841126d94ed62618020806b00d40c2808ea76704340344f059e0a013a9d8c78f14ad22f645e87f9011d4ebe2bf8181024d4eb60cc81e8a75705bc15f8082a753)) (q (ReplayFast.packedGroup 6 0xadc46a54938196006c118524f82ba493aa48c62f26c1523e45d88c51181523615c94808257006c055812aa3c701bc2c191e30bb9522e1fa822ea02712a4809530f8afe4c3a9c4c5792711522618b831b045d521e1609480a90b0c7418b80c8a907000c9c6548182ea020aa3fc0fd0162031a13dd22928dd09ae13d826b06c951f636b8d62a8f7432c362547982be04e2a3bc8a50e9951d606e8364a8e712a451f546b83fe51aaa38c27f28df12a47e5546d81fa02c4075546b856a4e92231c50308c5438613d90e0a6c30ad49b05073866a4d0a095d073025551a62bf9468a7d318e44944623a1b60574266858f255e4fa43114165899a059484a5469828616c2a33c51f0c454cee1018250a0374cec80d54658166518e0af80c6a8c3196433e510d85824e92136c26d2219517e82186a68bbb060c2c185dca5cf0ae40b192e701155176059815d018d516e059815f018951662c78136a8af1b3c6c154118b2a5042675c6db0d9a33aaa2ac3a10801514e3228708a5234a4426350c9829e18049c588ab219145562669154a8a3052c0e152518b1e4942a27c60d289b10cc0e1544b8296054473e5449a82205f2a22c02b028e5114a23cfa500f151162bf81470b65510e19a816b288311042014e2f9c5e05140a88e4c9c5f38bc0a38f08a02301e48088464a87f15fc2bc8cb6a87b1104003543b999e18246645439999a1b4466754378bce17b42b754358bfa182474554338e821222a18c14d1ed550be81a90b0a85713542c1884e80a703b41298052a85315fc2bc8e44a84f160c0c18126a84316cc2db84ab08c213caa0ac31d063204e2070c0e101ba0312a09ce5b028e37e2a05c6050c1e3d2aa01c3ab09a14fde2c792dca7e702cc0af833501954fbe2cc91d4a36b0a5c8da8292a7ab006c0995361866a4d829e5c19922e645829dfc01f04554ebe397833aa75b1d0c07383649deb1d0477a53ab86fa4fb29cdd42311153c3e04e8f0e820302740805175805a45d2800c4e32001463e251918ea367050c8d9514180de45029cac71d280540560a39014a5f7138c9ca428f899a0a3a977c4d325dd20f6249883ca58b0db49625177a2ee4bea718c2ad1c614bd626f92f4a707050c9d75319855a4c62747c2a51d1d4b1e1be92c683f70c4c0fd48e3861e238a363c4190d8d4e0604d93aa8b97137c2e5440f881e4fba99cc71127354b0615a93808c5b1a3c3165125855e4b022c8c59122494abe26692ae82f713340bd52ff87da4fda97dc4cb08e123c634488f0a3ff47fc7b3cf6702554bae3e587db00a145562c79154a06b40d423352b381ba06b277fc0411dfd498620b82daa47309fc03450478af2177235cc6b90bbd4116020849f1f96116408680b302aa47f410f80c5208a0cec61190470a7a065c0755047808241148238f5b0e86121a89ec6af012544de0598c230882055496e83a105621314a04829707fa0a540cb8017065e091a783c17f1e0d41de2818c72a09f043c975500782aa0664a04841503d93e5e14d91169f0f0b44183479388b21e4a787d007020a0554080903727593c36168938e98e704148b54425884a1afa62dcc7318b53c2e08392ea9e0f02cc9e546178c2e170a77fc49f1f953bee19a9173020e0312639c6d718e53b3e1f193ea9d470c4c18780290435239622988e49ce3058483b4e3186220c3c0a8877b07a5374e01993389adb134c248937e99f316249304c258b1e059c2e44c2382b23e5a080cc2300c604040324c23807e00f4088890700d13086158839d059e0a42360c39d052903962ca9238800f3c1c0038cf901ca44fc56e40e58d82039477d800719f2123477f92d1281528fe08b8066831704349ea40e59ce203946b68dd309b21b04245800719f20154785860b029a28fc77f804125323c340c4857925f603b40c5922b0fc63a8c0148072947f001c67c80551e1603946b68dd309b21b042458c25184200e436d8ecf0d9a3c3c51f93d30fc63db443a8f7524460b1478684eb050a1a347d3862d0d8a193432c87950f3211f48df8117247614ac3a98570947f0394a158d6c9467129c7c346c195ba1b047388007227e33e2360c0e51ada1b04785814d146622343f293d325f201cc14d82a51df600a4a148ece94671b04785943712111b060038cf9226e03946b688e11d462b7436692cb1e1d03960728007095233e2072cf07209e4acc6118e31000e33e46128c211ba603940bf818127e639c430c811303e201a40318385206e44bc7678417083610545198a57147e0b1c36040e5800e33e482792b31412039461184d927063bfc01c92ff011e3b3c3f9887908f619343668f0f227a069c0d282d50f3212fa9c1c0412532018c08981a6a5ff0b7456e504f800e33e404b8e710102413c302860b1e1a3c2c847c4cd211d413e0038cf90102374c26c8c231c62025c738818101323b3c959904f11163db4443808f012600bc01c82c71dfe3c3c94c84e91e1a120c2c193bea567001c67c80812566026476792ff235e3bea97fc00719f2123477f80411ea21b5478752b38102001c67c91af1df6123477f91d38082440a611c15d184544de02a8efaa16b139c2634c239846020277ec48d1f3d308e0038cf915ba108615980990105062e7b68887011e024c2ee85df005e00e429586b51dfe120c2748f0e800f062c6b680072829) (q (ReplayFast.packedGroup 6 0x4f9489f830b22be3e1e36b8cde8617543489f94b508820aac16e802b17d22f8c5f38be51d6e335c7c38ebb10924b84084830b02d63854138828322a607a2a86d13f296a11047e054b5855a0aac040915f19a14f966d88209227e4f9246ac62f11a94f9613c82ad2a4e02048af9552a057419c3f293e4841308246d8902b17dd4cb63668bf191c23b225f7c1b1005644fcaa5807511c2337c5f88bef26dd40ae1048db105ba1b5c815954f227e5542815c02b1b621b5c10486a9227e04249968081088205ac0f4817f296a094c815950ca96b0c2416294b520ce3dbc04654b58dae5432996d13f0dae0b741d78775265a3f042219160a65b0ebc3c3932d20ce3e844708a55093a3aba996c02b19ae343c9968f9ea2c304240b6851f296a5412857c2af060931260599160943b42bc9d2420984f2081c6d881b105ba00aca93913f259655243c38a1d2a8601d410486cd18b631dc9b74a1d84f2081c16e802b0dae02043ba955120ce551452a8a1d0d9612747d08c48aa934b2c89f82071b6206c416e802b2a92550c03a86cd18b631dc9b78d20aa93186c13c95271b6200ac36b80810eea04240b68fc10a3e531c8b581eb22920334214843b002a02c40d7831f0b124a3403a87eb0fc6218c98383d5028a38eaa5ec2af052d3e860158fa0a24f05b48934f8785623e1a6d8d55b297a0a6c15582ad1b6e36c42208f872a471b346de54bdaab644fcaa48ded19421b2c6f582d12a323774a91802b1b6e3e7c43987ed00f204f443488751bda18e43658deb0eea05140a894b31b36379c256941f24a254147e0841529795526aad913f0dae5522aadd5612ab554d63669534aac751ac0035561855a0a6c13c9527060a020416886cd1ba1557e0158ca92aba4b3435480750c5e53dc9058de4aabb1b346fb555baab6551e6f686cb2a8d482e24e920aaab71b5c0848279227e0b740158ca9172e2e6496686cd264601d431794f71bee140c9a88de5251e44d4aacc331244d555e3e483d0aaab18bc8ae430b855a0204220829b0615457e15686d7287a457aaa9c2ad2a4e4b2ca9555518d96344aaa7c02b20ce23845f18be710923aeaaa6c4eb1f4d552e4708ebcaa4702042209522aa9332a46df863925993e8626f8fa0aa8f4b2c6f55545a0ce43ec90b53cb8b1e4ea49e555439a2a318c6338f472a83212483353cd85764f329e5c16d0b1e461405993caa8871dc43ba9442aa7f140c8b555278882549a887c09d04ee443aa9ec19b02b20e8485e484989ca00c43f187e71eda1f7c0478f891092013a11dc02b047554ee9658d12aa73489c3c9553791c236daa21c0810576510aa9ad46b1ba154ce34d8466aa630b44181552f8c5e1a9aa96d3ef027554ae3668cf6aa5319e432685ca841300ac035845309b201d43e793230d9a40cc3f18d190b3e0822996c1512659549e15d830aaa4b5474393867eaa470ac4183552180d6136410442338c8a1cac119551f8cd23e9a8afc031053600ac93182c50606094c02886a122bd498e01584d9207a1a8493152a18a064a82a8ec67f0cfa18a43254c4980621f9c3ef87e31eda30f426c86cd011e40f462d8c490eb130f601887e70fbe1f8c7b68c3d18823cb4272808f207a2126069841105922122a7bc02b29ed546e1578302aa3313a432b8fa6aa2f18e435353e580621f743f89059207a094c9f25515821e14942ba4fff8a3a3ffaa89c14d21eb1dcc87a5011805617042e38503027a4042a88c58f02ce171aa2dc33528b51cce3a783390a4a1cca877c2991fde43baa87c2ad1f8d54364708cd6a82f0054a0b550ba5a23aba34cc6010d3154260bc85c48b0b15fc2c2550789523dcaa2cc15b28b1541630d851f0b89540e084861b02da17140f692ff019954063a9838ea98f042428f94c6a9f3123c888450f827e143ca7c54ff88ba080401054fd8d9e3d1aa7dc58f027553e609f9240a9934c342d948c58e4e192a2c0c10d294d11e608694c880a715d4029867e80771b34015806b08a61f3c03a9323206618d431886930fc6213c43a84f70b02173c45d847908ee231401d864ea9ef134c7d054f582da1712a79c1730b8953c63488292a9df0df41b254ed90d63e7aa75c6cd1de553a631787cea9cf0c6418d9070a9cb1d4c2b954e3a6424192a70c32f0199537e0b480c4a9bb4b041d08159098a04daa6dc7530cf9536629283390191535e2819386a9ab21a47cf54d38d9a1b5c77954d186620332a67c331071d53363a1873f0be5532e914811100d1532628f8574a98f05b406354c58212530e0b58335019953063bd81490b65528601994a0a97f432c21254a1804e528402854bd806611ec326927f097d52ee3a98364a97303543a654a1a5c611ec6e980d529414f1634693c48807100c14583fea96f1cf42b954b5a7ea0332a59c4671f5f3ebc35354b182fe39c2a4bd49708cd52be22988751eee213aa56c3a30e114ede34093b6a21b05d419a90af221952ae3678f3e89bb1a0c26e884ea3931a0c26e8852a2eb009c7cf8639053e096443991750fc247227c0c5070a0a3e02a54c04f00a203b412993508b2314542c854a78a3e41ca7e3d46b01012306460823901e23f1aa52c2c5097d528e29a87088b2302d42c854a18e9a3fac460549fa732229aa4ec4b92159526e25c8292a61f01bc98754998bfa332aa4bc62f292b) (ReplayFast.packedGroup 6 0x12bc9a6438f80a6337c06b8a73227e3f3c27b910f0fd620b43f3886d1106140c3f48fa310c6410c2458af728b202043ba86a7095e1a1434382d1071e10a422190a307aa0f4418f839120e204249b1438fa27e3a8c22f838f21462d0e5a181b10212458468787870a0e14142d987d90f921fec0798a7695ef014c66f80d714e644fc7e784f7221e1fac3f3886d1106546428187e91f461f8c7b688632086123c6ee945901021dd435384ad095e1a0481e82c515ee10a4221917f07aa0c7c9a6517f810205448b08f2895ef123c245845f071e2bdc9d7917f269b0204084916126c63ca414c85b30722555a57bc67f27d645fc8b08af6a2ff04249a64af78f0e3ca48bf8af6871f1d4c08a867f2a3a1cbc1c754598882510e16882b106054c5e8c8874309d24a3c32b920b0cfa1d4c3a7864b0e0a1a2490ac425244d443e66f9334a14702040a891611a1d13de89f8a7301ae014c66b848f09ed3f3e245862f0c72335c5f48be5091e3abc32b84e92322482c98b86750a6e3d4c3a794be9efb0ac488b4a7380a6124c24680d7227e5464486c6d71a19168ea8c8c9e81af337c029848b01ae3f3c2d18f471bd6443c689803120ce1fac3f190431eda510c53986a7095a1a044868f888b473f3c7be86831f9e035c66f802b00d6114c53990a309ca419c3f587e30fce410c7b6884f10da1a9c81e857708d21b2c3b885a3058a140c7a091670c3612e42e050a39f9e1b2c6f64fcf80a6124c3794a7381ae18bc11dc2af2429035e06b82b114e6014c66f823b1efb44fc7be4a7380a6337c06b82b10de608ee2458493091e02045398f471d7637ac79687750c7208ec01890670d4e1f8c3f387e9095a12bc7b6886d1f46023c441817f0a060424a818f3f02a242942d98f430bf6503a539c4930d063f3c31c823b0d4e1b2c3bd8ded1e8200c483384e50fc61f9c7b6886d011e220c0bf85032a05035e06b913f14e63df668986cb1a2929ce06b86f3a27e196e36685118dae3482190c64b0cf5035e0298cdf091e124c015806b08a601d43f587e30fce410c43694250c72220c06b80810cb6144479640d78a0601d43f5882d1d461f8c7b6904300d61bcc7a38deb18be1dd401886a7095a1a043428687207a023c1628411052607d47b1821b0f96095412d832109f2035c7be46f380ea1fac82186830d4e1dc43ba877b1e82186ca7a451199be00ac03a87e710da014c24584930fd6410ca1288830a0618e441687e300d6117c229865b18ba31842888f3f02d63e8408490a31c8e051c539451182e6186c28891490de619541029317090a30847a992270ea6547232dc5030d061a9c3b886cb0cb63d046f685a309ca213aa12cebb1f9f1b2c75e4cdf85560a6c0298cdf25965164245845f227e3f3ca128cd4a8b3123c249848b25965116a128eae99bf0ab466f808119be014c24982ad227e54aa243c041090d51060cf85f0a2634a348c18043008a1d0411593c9062e0d92288c61b02e6110489894410cb610043988511295944c63bf87810b161c2428885372292140400a848299bf014c15594450b0e014c24591310556516466f86cb19b95166155848b08a6124c018848f1d762fa45f28eaf0d063e840848e1520023ae494686190a72005c02180450ae63084a5d54458b0e36dc249913f192d507613b915ca1a740dc869515f82da5412782c0311e0944de39f84be9f434b74260913684130cbc1b2405391c208240298db09c5f1b5c6fb40539c5e09e41048053055a4b2ca9a420980a6082404e8fa1283a457c08f469b9116223c7b687df25e1047e470811f09ca137c75d84f7aa323aba08fc2ad010223845f38be3005601ac22981210fca21ac039846708ca18d4318869b10a613dc08f541d91c24f967c38cd69f43014c1048e2f22be3e828a9c2ad1f8f1b5c0034fa1813a232a717c23500a52d4e19a8a1c846b0ab411a458784f251aa11ac2791f8d07ee156808111c22f9c5f1802b00d6114c34184e5109201cc090886b10a6119c23284f70c6a18c408f41218fba1fc4978411f80622f9c5f188530aee4b7470a811f0242161c56c8013110208d40fd48cb8d9a1b5c465405391c2014c5a98db19b6e31de36b8dbe96a7014c104809d05ba09e45a98bef8dae557a5a9d54700a7082401580750fce1f7c3e7862f11c2027416e805317de1b5c66b8be317ce00c482c954f1092094c5a8d20b1f423aba029c7cf0c5e09e49e6805291974b2c690465b8c3653ca029c209005601d43f2888d0fc64c8c3e788e1013a0b7422980530cb64b2caa184d90d9a13cca90859f1e991d662fd934a8cb7082404e8053005601d43f587e70fbe218c99185030f9e18bc36b88cb010200c4aa28775259603b4a5486cb22d60c7c79f8e2f1c8e0f543e4944480a700ac104809d11c201d43f387df0fc63db416e861b007600c4aa2905900a64b2caa184d90d9a40f40478c5b18ee1d62029c02b0412027403a861b00765514076803104f21f3c3178ef50fce1f7c3f18f6d2646140c16e84530dae4b2c36586931f423174796849d0ada014c33c853d0a6e14e43a9874f0cb619541b287091e86138c800808f1c8e05fc1d49458807700ac03a82790fc61f3c3178453119634545a98b5109b21b34a908d210aee482c686803b283a347a465c6d70d9654ea185d4771195082610482ab1b62))))) (q (q (q (ReplayFast.packedGroup 6 0x51ee7b688752699449e04e91269fbf419c0158be726dd142e06984111fbd13e6101829881a313e4068850b112e03d2a3bc7770b6d51662718f049b7f4c7c6df5445816650960aa80c49d3f081406e8e9ea76706049c6514f8a06453a9d8c4a109054e46254818aa69b40a4784506f8b2a4b7207ec0fd20dd06f6017946e836b06d40de8f04a2a73db48a94f8da6363e3481e532d9bde1b446f852f78fb64442910c4e50b06063c97b521583124412898cf6d242921ee032887b00d13fae32694a49e13172c9a791051eea08f48068e6f9fd6501272bc2af059e0c126dfc36517e20c2446ac41b0d890bbe25493b2823f107c0d6403b85de00ec996811e85df0bbc1568081023e4b2c01d84a91b7e0ab401d828505de23548fa813d029a1b340c58f0891ab00ec08f828511a936fe08f82ad05de014c96593911cdd047e470803b0952395c6df811f00760a1401580750f9e1f8c317950b1b6e21d4a944e5791c250946dfc11f00760a1401588e100ea1f3c36687e30c5e21d436b8ec925a212a433c864d1d6a172c6df4e0fa7d603225f8c2d32261047e02982ef00760aac1568e57023e04f409f814d1c1e488475042ef85de00ec5f8932da9d2507298bc15f1f6d4b6e21b912ea1231d0439e867c85df42441588bf10056238403a87e31eda4b6c6db93171d5e487c7ba8e15058a0bba98bd2cd00754b6e01d828505621b5c9969117002e51ba966c2851dfd424601d805311c24242931c317063608aa90ace7122ff05fc8825153858a024a898c2d506c92fc601d8bf1221f09dca3550af85a20c12817d40d1c3b40bc97c4bf180a600ec1558e1d2122047c155829b027e05345f88e1705de0b44851c6cd1d8142461428bbf177a51bc0868017007e00f46108365065e10f4a804e1da122047c9fb859d055604fc5f886d71c39424615580531cb2014c5f7502b82ce4b6a814cf750d66172a763c3d70891397e15882ee9b770c5ca774da185a241c25f8c2ad01023adc9fb8e1497cf01d43f2888d0fc63db426c954517c7429c0dc934a972f0b448484b5187b60312465c337065e07ec1b2459f90ea1f8a177d2dd098a4e3a11ac2bb274907ee3cc859128f5047e35091f4807700ec08f805300e202840fd88e119ae09e4857411f807601c402980a103f608d408f82ef005600c483387e70fbe014412990ae85df00ac01890670fce1f7c02882530f9e18bc47082dd17c62f9caa7954116a1047e14d88cb023d08d6029802b1b5254dc13c82350f9e4c8c03a862f0a061fac3f388630fbe0bbc6ee8033279a2e5a177d537046a1f3c317953704f244c46f6403b83f601c402980a1005601ac22982ef11c2167c26c8bf10d9a1f3c03a90330fc61fb434985fb111215dc01d85fb197a33743028cdb09d645649838cd497e32384029802b0536232c156829b197a33443668cdd0d1a54647868cd5243e32b22cfcb9905df0b74015806b08a6238417784d90062443c5f892cd2a8a419c99186d7206640a41bb87e30fda1a4c11b825f1eda222441b808f0b3e22fc2e881b90c212fc617781fb00e2014c050829b17e2232c4708053005613648a98bef255230f436b90b11d6a3b0c763921f0b124b7470e4bf1853607ec03880530142232c36686d72a322fc261ec4d9111a222c44787e51eda1f7c2a090a70366485a5f7c6d71cbd0bbe0fd807100a6028416e802b05de1b3403a94f719520bbc61e827905ba2fba61ec02b00ea1f9444686cd11c2014c6d08dbd216245646dd42ef80a60a6c8bf8279060207fc148841505dd232e13c830485df07fca35822b066211220fdc02b058a0bbc46581fb1942341426f80391f1223843f88cd70fca09e4a87807483f70b1416e802b205623840fd954520ce1f8c7b68f7505a230f20fdd02b046a238416e82d103f63aea815c053005636a4a9b8ddd04f200cca8787cf264601d431785030fd61f9c9e688630fbe2e5e04094a902960c7c6f6877508660f52465cb971195235614d88d499531b5c6f24b97858a443c36682d11c5d0bbe0388053014212745cb82ef1a2a331c4708cd704f232a4a878a2299530bc415d90a3148d0bbe5cb849d00e2014c05082dd005632a447082ef04f208d43e78a230c5e0bc415d920b2056291c040954309ca10cc74042ef88e60b7422f92151446553c1779316a42b238416e829b03f6511475d4ca99bda54dc13c8ca90f9e18bc898d20b0d9637aa654c2791bda0a6c1568081259607fc1678deb22621e849d88de8972f2e5c465c8e111963e1a5ccc6d719512e5e24e82c5221e485413c86d70d9a2e645cb80d71bed4856162910f22ff238463b510f8056136493188f900e9428e21980809a1b3434797848f1a29343624684931a193f3e39e864b0ce93a8e18c831b0531337e0a881451c8531260aa8c48976b30fc2478b40968718e4a594af78d06479a539cbb3176a0d9227bc4e3109d035e32b928f09d24644905867d0a6e19143a990cb2429014e06b92cb00a50e3e15d830280a729cc06b8053227e0e3c68a848f2a323cba1c7c4f700a6035c539913f1f9e337c015910f0fd61f9c3f49043105a218c4368fa31d46220ca8c838f04a60a0c10c821d03ea07e457b911705f20ac404090a30eea1a9c257868716852bde18f850314e6035c66f8053091e0b443469117056202048bf87750d4e) (ReplayFast.packedGroup 6 0x13647b6808f005e44147d8939f167e4a345a446fd8e0a244c37e803908aa2ecc26c806d06320c74938813d00ee1f8c3f48f6d1f46023c911817f140a04ec5b68b5a8dfb244c2398705053629cc14d82ad05561bf49318ba117ae2a5e0af92708dfb0d541a9834906361bf41ab8319063a011cac58b3d0522115c1234a7380e2136402480230922028461e8f8d09e606d42a0491386aa0d4c1a48357122636843668a729227244c38284d900da0d4c1ab9271027a2a5c3f187e91eda3e8c54c8b3f167600bc0068ba5251a06b25d2c319063a281409d8b4716db15dc30594c896770c6418e8bbc9533136418c831d00624e7c81e922302fe0b1409d84c50b2a311c366905b18e12a5e09e854100ee057c1568b3a940b0c6418e94fa9227461c36b8c4c8e0b1c1437b89132b1a28145d88a970132461c5d68a99005e00e4a15904b17c2192c9f48c269533461c7b684d906320c74047922302fe2a645d39097188d2a6626c8f6d011e05fc5d68a9916da22344358ba11dfa49ac5d24bad857a498a54cc319063a04ec25b9268952f2ec47b68a051226136454b8b4700622f3c8534a97922656345028a9702ba2a62597d09b02752a66489958d06aa0d5c5978a99174a115c8258b81008d2e8e29193769703132c9394a97a4e22eb45978a97174a2a662498b80952f2eb438186f706320c5c48085f7057e0bf43c48ba30ef6053c54c8a9707622a6a5d8ca052b1a244c44588a9183a2ec49388bb38dae2ee25d8cbb102ba2eb25d8c13d09b2182ca06848b02ba2cbc366935509222ecc5d28ba722b24ddc9298bb0983b222c502958d12262db40ae927096db461c5d68ba725de46bc5d24a05ab065632489c4d9282a244c5b681430afe4a1c45490f516f5244e1a98357023206940c084d90e061bdc18d8319062e0c746368099122a244c5028a03004200bc04787f12b2252043c494d71839564684984d900da182c0a1857f10a61a542d94c6d830213646368b470c16050c2bf9287103622a40e085b101da140ca424c6dab0a1b5c636558589b2060485387f1212600c4036860b028615fc8d985b300221a5442954d7877a284aa0ad58316e54da615992ae96e72dcc6d0c31b06323682953c52729094a1e7b68f691ebd49c61a9835706320c740999287282931ae95387e297a305fca084bcfa44605fc5ad4b818c16009c5c0940d26d22234076886b29ae52125e0c6610ae12ef6911808f2b0a2d225adc319063a2eb484b8c6a861b0c345ad957c970712740234b5b8636465c3668bd0861b2e0cabe8b5b2b222f045de830c97870abc9314bbd850a2c945de92bf0fc63db418d83190d9a2f449688bc31eea2cce1629070964b0c6c18b9270861b55f4ac88bc116b62e0c599830d09222f0c59292bf177a2e763239560964b00c426c87e31eda40f404782c50d9a2f440bf8319063a416c8ac84c5179e04ec0c78b9c861b55f4ac88bc106360c5c1868bbd0c8e09e4117430d96b62ccc0118b8300621364592830d257e1f8c3f38f6d0fbe40f404792172636104411b837701a6209441d86cd05953e3601184d90fc61f9c7b687df1f1956465ad95912aea2ccaac8cb5b007612349668bc2a4c709dc931558f8a465212ac6c6d716f53f462498fd0ab1755d47e8803a96e72dcc3688b7aab1318742b6518788b20c6c18e9186ab0f147cac0533182ee4cc2ac2c17f212d560e0bb81aaab030434a42557f808250aa19ec33d072d55f636b8c0caaf7163ca0a557983062a02abbc34d06b21122abac493007555ce40d81c0a8f318bc281846e874b02cc1d294788b6f053c2db5571855a1a9aab7c72f0e1114de7a286011e8102e629b80b8aadb55a4353556b891e00eaab4c62f2ac1118e3178462aacf1b446485565891a00eaab0c5232abf128c237555b827e38d2aabc2bb04f20cd491a5427897a172291ac0cb00364e9250ec023066a00cc888804f04a603b450e521b856254a414a801b04060e7406580c7065e48d2258c5830962509a05cc0b9243515162fa85450bf154dea9b87e6aaa7128c33c538fa71e554625c8691231d553e1c8813aaa9702cca3c55498afe050c87a550f8eea543aaa3c37904bd16de3bd85b6921710b4485542b88ae412a356c583030604fc03584e10a1e01cc00887e3110e50ac35685deaa871294805534780524d1aaa0c975042225faa9dc2ad05563a6aa40c2bf29013f261428fc896b31b5c6c84b5796b22d5c1b2553790da11a2a09c14d28254f3e0bc92109c3b3874977477f8efe4f3a190c73d0e821bbc37d8320a817182ca0555358c1a3cf2a94c2b105253f7637c8fdca10312f425991492102171aa90c517016a031aa49c3352925543e21983d0a79705b49e5550da50e04e213ac3f5019109a613a826906c94ee616793b89ebf06047af938ca927119c232862f0a06524a967c4d3259d542e102865ea9ef091c1258364a9eb159c33f50cd874204ea56bc58f02e60e8456b81390efe1e0400d80b9219a0a5aa79c1471f6144e689c91b48a170ddc018903d011e08dc28554ef893a503a30bc58902da185aa23c02b02a2511ca74c777214952fe3138ca4a81f1864a0754bb8306366aa5ac0cd27d615d2a56cbf10d8552a626285c8a5e7135c6f950d3820a434c97954a5805601d43f3886d08ce1f9444687e310ea3db4991934d2695)) (q (ReplayFast.packedGroup 6 0x140c8b580c71c4e02d4058818f0a8639ac2fd856c963f3b9c03884730b9a2c7c08495b31db21234a998ced25c23bb45a3c51f02da186ca3f95210a862d1a970c02b0c4e22343f2886b25c21194a9f8e26aa6756cc76c802b091a01c46e48b1f0362303c605804926de1504051813d2b963bb42bc95330c4d572e0848bb122be186c7e081eb07da0df4ae4c419088d56ce6e48071163e0424291916b1c4e063cad99104963f372401c8e67014a540c24684911db233b402a810d163e3bb429588bca19b05fc86655c7856e3a62057d58f099613ac057512d806644b2ae2d0cb17d5570e98395c1898a47b289ecf6d09aa15e489e8dc8ab7b124cade8cecab7f4b9c00355bd891a56baaddc2ab27d151eea3d87e2ab7312dc05755b78ea648eaadacf752b671fc43f2918fa57e2e7474c40af88ae02bc8c7558f8972563a5e0c4eb09521b1436187950f32193432c865308fa045c8df852b178211baad8d2d11de556be94c8edeab5b16642cb9146a6e72f840a39372aac70ab4ab155159d3252546b1529586fe4fd28d4c31706fe0d927fbc3ab21dd152e3888ff72529126e020849b235201942a58665090d540e8588dcf24454bae22a803309224baa7c5c02504b23e2a84bc4c9212d1d463a895148e67191439954e38a3e540a99dc2d7267550d63059434a08b2e94822428f80320a3a8bbc15d22ed4a26059928886531c7419440b98b2e02e2a5ec1ff297951b627594e2a7c700f4a364f0d8d1a3c325e3c2fb178d024626f8090a2fb13ac8be4efb82d63bea802c635200947a601691e8a497000c92547678ece131a95dc2590046481c7b187e700164f8a7f8cff125bd4a7694e88bd0fc64aea89ec189227a568aa07c4970212148ca074a33813a28caad5c5510bf1448628d9120ab530424291916a9e133db443a8f08ab4f00ac90f55a5816605742ca817f026939ae26c80311cd64d52702c09b02d238128edc6c50d7e0b1432691daa2470b1489155a389c601b47b6884f001a488aad0c069233a47c411280c489bb115426e559f83460e9ca08559d891a5292acdc4a92471454e4469153111556660c08a80ab2f009412c8050ab2b05c484a559384a621aca4b558f8d16463aac6c1692355562e16290acaaff3f1c0404be780462f9a896c4d3092244b292ac48f28593dde22a8f7724a955f621a8006aaf7123c8f654db9ea2195c82d804305ea536c5f85537850a0bba94dc1ff22711e2e272929a816f010c05b848301ce1e2aa99c02709a601ac2478453111a1f9443588532a6601d2786c2b11e1954163b9877b000d439e15a90e687ff1e0c1ff54fb945e1a7c51554e7820a05ac0f454df82a24d1aa6bc02900e95326807934ea91f0f6c14b548ba91608b2a18c01500c9509600b806496471f145914af98f561ecc3d38af896471efc591541585e60e148fd53e9805654dc03c52e980a2142c90b52878b1e05842e15269a862053494188b300021fb48c95263857217da1d2c5990749495e7e0816d17624bfca8252538b12146c92b516da89242f285ac59508b242d28a9c8071eda3d7a7efc02b08a601ac2bf8fdea1371fc443b9028a12f149c30b4fdf909e1f8c5f048498fc63db40f788489f1b05d40424f658336447263ac78708962932638cf6527a531b60a38540988f008c03c4c458302441261ec0770fd61fa48218fa3186745b43534c2782d22bd258fc523094a15c4237866f00d12bd604b890084c70c9495a826286530db419446218e721884a474af195ea309c57887b3163d309e3d887c915f52bd63e287c30f562bd260ec33504612fae22b84c925852f860a3807285430514150807894e7008c2488a7305362f9a5ebc49109a64aa242fc03110bd2f3e17d8c2a977b106c20a876e97730c6c18c82af05212ece36b86cd1b4231d25d8c16d021247e25d6c80702492e9e0b48ba0974b0c5c18e810528492e8618b831d1ef52db624e8b6c97270c5c18e94de96db195c33e4b5b82b655ea5a4c10529092d1e254856c947b0c6418e8a3c967f0bec082958e967b0b14a734b3b85b63a8a51ec159026528de2498fde85f71b6c17d4a09885e25e2502c2b70e0925460438913897243a2382c35506a60c6c18c8291052e1a3416d430d946e28f41de8a4c85f755f417d830c8dfb0a14a3742fb85f61b346d08b9285f7136438286fd030204fc9cf82fb12a2122c5028a0912264b7c0398b3d0002000c88f91b3168d282614d831b0632498c504804116760a44a1582c517b6024c7b792de96770a6c18d8319005201cc3f19153052128261558be0940b136438286fd03020bec14d835306ae04640d2807108e600e490f9565000600a48d98a0492a3136438286fd030204fc54c82fb05364e7c1a9835702320694038803b281a2544239921f00522816502926317b601545f54a0586aa0d5c0508047140925464a880a1167e2cf424b8a0895332234974888a92a342c4a068951184e4a6461942fb86a60d5c37e8119034a1c1409f818109b201dc3f187e51eda3da47d8888d011e44147af8009024a15dc48982fb09e600ec2fd8951184e452c6194951aafe015462242fb8e0a1bf409f8077122613640c087e31eda023c01787e9103e0d4c1ab8119034a122c4a88a0505f6019c07684f10381281648a904a92a3254482549138dfa0604382813f0fc6) (q (ReplayFast.packedGroup 6 0x18542c485390f26452c9b880431fe909be08993bb050209bc608819f033a4eb4a5b89069823044c04e94cd03e240dc0314c0f89724ac210ec5bd07e61e1a10bc0250099001610e8005042d1db63b691b4981b46dc7cf48d1a12623446194c0ba58e03225e0cf9f168621bc257908a968700b45a14b818de21bfc32541a98bce06a258fc4751a15121e1ac834b05110486773811f890e122c090811f1de256f4a9f4487890e3b9a51bc15d2129195626c91532819121e2438ed90d3a04822c9c17524c5121e6e48121023e3bc4243908f1dd9121e2c984871ccd164e26c8121023e3bc4305940d111a222c4038f6d1ebe389c2ca92ab02fe39ac88295af19d9121e090848719da025c08f8ef12b5e04840b495330fe2223488292cf02fe43aa243c11f1de2507c713857f181a304410f8edf0d9a3bcc27584d900da114c243884f0d0255ea243c02709b201b422987db10d24e1c23394a10d26431210fc53909ce042430c8591093a4a34a7791830ae6149432a87530e12489c2c994408243047c7788c0f1816358c10f8ed900563b9cade81211dda121c58f8edf253233b451b8540963f358c0908eed090e047c7788ee7043e3b64ade8e1d1cce507c7138dc9153300ac5f08a4191ca47d43f2947b148128de6e4902f26dd048608f8ef11dce087c76c95bd1ac604846e48ced11c23a6413f9563294a1b34ad88ede82433b9c6b1811f1de2087c76c95bd0056303c60588e11b923a6426c8a3702420a6c156886b000e05e4a494a49a20a373c9674a41911a4b3a30bc51f0c2d121e08f8ef1029a399c0a3941f1c4d087e2438edf1ac6087c7768dc90072137c08f8ef1181a30447738a4117ae33b494f918f2b6a12e43f182c510ea2f04a754a41948233b4733811f1de2507c713803909be11546068c11253e463cada84b90fc60b1443a930f17823bca520c11f1de2399ca0f8e27028e00e426f8c0f1816008c6368491249a1f8c3f38f6d0fbe142c02744879dce047c77886cd22b23bca10fc11f1de23b9c3668ef3025b1a345f5411f963e3b7c08f8eed1dce17f46e4821f090e389c0c7812d19da39ac5c0412d843e04b47338b1f1dbe025c8b24487816604b4733821f02d2372408f8eed1dce17f426a8b1f1dbe121c25b919b19da00c49398ed926aa124c446888f0b6321ac95b4487843e04b47338dc9023e3bb477385fd163e3b7c8c2817f090e466c6768e6b24e63b62243c12d1cce46140bf821f1b92047c7768ee70bfa2c7c76f84cb1db239ac8228cec843f047c7768d63043e04f40a381511c4e001c7838ee7023e3bb46e485b10fca2234313848b0fc6221c7b685fd09aa15e458f8edf10be024c82385df19da14ac35a920b090d16c6606812d1cce047c776821f028e389c0598c11163e3b7c0a8800718463bec95f8e98843f37240968e67163e3b7c52085b1111a222c3f28fb1043e389a2d8ca411dce04b4733811f1dda17f426a8579163e3b7c5248e270166087c3f48fa30b62140c6398ced26aa414c76c421f88b201cc03b8541005233b474c8041020a087cab14a499b923b9c08f8eed0bfa15e47d887e3115201dc35185b2948337240968e6702d605540038e271f621f8c1e4c2ad00ed04b66e4811f1dda3b9c2fe84d5163e3b7c2e681b1031218741e48e27227a358c052814d273e2a6450789fb19da24240af812d0082122c003844b1482018c52483b1017e28e289ec11f1dda3b9c2fe8dc90b9a06c430e83c91c4e44f40a795bea27b047c7768ee70bfa37242e681b10c3a0f24713815d016627ec053913d229e3daa89ecdc903123b9c08f8eed0bfa13542bc8b1f1dbe22a47b688872b4644f404985df0d023bcc162878d09d21b121e4c1890362173408c81431f62069c40d88a9141e2a040e18699014a01ec0ba8ac10792001a5c0cb811db14a7629584e3029a4a72905c6571de512260b695ca823f2c7c76f8489023e399c0b695cb1dce028c96894ea89132c7c76f95cd023e399c8348ced1b9200c477384d50912023c3f8886b163e3b7c249802715b2119c129862f241653aa244c17f031e571a08fc4891dcd02de738925102c202dc08f45dd827e5452244d5b31de62c7c76f84890916447c76c849325a233b2244cb1f1dbe573426a86052b9e389c858888b110e1774295888f0fbe223443587e5163e3b7cad98ef309d24d6c6b1817725a2195c67694170911573e3028b1f1dbe573c92e8cecab9f39c480b8ed902fe3b9c7358dc8ab9b405c76c46ad8c0a00ac35655b38d9a3b9aa8acfb10fc64d6a970c183027e3fcc9ad4b1f9dce2c7ca754c278a3e188a58fd2e1111a21dc3f88ee72a2a33b458f8e67242a372258fc877163e358c26d8c0d1822309c04b919b1b923b6425984b90072123423d910305de1934212803d2451545626d849125c613cc2ea885f1b914b8658f8d6309b6115443592e1091656cc76c95cd1cce05a47738dc900da00e4a99809719da009c9c3810908ce140c317916b018e389c055818f00262b6410582532a2954ce4359532ab9b573425492e0ab9b4b842458ced00663b9ca818dc8ab8f39c471355b389464b8658f8d6325c254fe5d18ed8a5c321ac9708dc9007221ac58f8d631dce1234a818e6702d254ce0418efd2b8d4b866e48ee700722c7c6b184730b9a1234a818e6702d2042404b8ced270e) (ReplayFast.packedGroup 6 0xe041ac81e1089a105c5428ace86b308841d783ed07ae0fa42b2855507d627e41ac91f5081e2a3433d8083066a2d5a207ca27145e287c5148ae90efa28c447e85d3081d2a865178a2d0efa1c4c48188ef0e8d2a36084822107da159433d83e907d60f5c1c08317154a2b445508049017a2b4c60384a31daa2a343668eeb265e4392569ca871512083c1218a1495a3159474a8a870d422a22552c33504412a862b284a919ce029c4fc4a8d8c723b84544caa51541092e544820304960a42121c28904862a22543ca8d150e2b945734a878b5a16ac5714a1595a228542d585a7150d2b465688ad30b522a2a574c7b90f522ba25abc2a5053e356258dd54b074a4752544c203276a0a5a50aca1515112b962d48ae48efb28bc50f8a2d0e161df252eca5d14de118452a467b84420fa42e281e50aca159c1eb83ed07d6157472b8b1b16ae2e0c33d4b5787020a145ab4d3b852a105c1234b83a3e60a525abc44d082e0a5258dc317070208842e281e50aca0cd42b3867f162e10dc7ad8674962f121c22645c584420fac1f680c10b892c46ad5861c94c3556c73a49f994c227e21acc38106b204242264aa983ca1132550cab11542169c554491b92360b9448b4399881a0e6255ac3c30ef91ace35a86b31569250e4a18020959f01740f080a8881f24142074aa78966509a552caa50b5216ac58b4aa5962216b458d4a8586c2022a110c2210212112a530c13d22ca453a52fccb51916051467a4a15959e16b456948f3896612dc2fa462b94be18ac50a85d314191f3669d957e8c5717542eb8a6084430e045428221096a02f42b488f3223618ac17991f30ced18ae3158359154918ae5538221097218ac17c82948c5747d411084b909661b1405e8a85096a0e04479911b0ad21f3433b862b093a197a479c10911e62a1402c8b8293f7105c1258dba88e30b3410193b505310886060838116ae4ebc23892ff27d602fc3b18221150a122c36385650aaa04249ab841b155e27ec2f98d8f00763c92609c7b724152d8e6ed803b1a5d2d5e5539367154923ce1ac93568ec7021417e808a86c312e414a424f829605146ff4221849e04f455383810ec64ebc323822106ba23cc3639357281207848d5836100a6304c0a88c3086c30d841ae8b6f16ae05245b148f3849e1d8c397822111e61be409e80c10f0a1712111c4b50982170a110c381049e1d8c39793af0c7e088c110813d150a030418b92470b164a5418284171b76092c3e684b50aca170a94ac381049e1d8c94a93aea48f093c1c08763275e491c94acaa704424ac2923c0bd044204f45538305082e0424923424f844204f45428aa701820e0418b82ff04f24a5419d85650dde1714041824f1ea51d8e54287630ad219da3b1c221027a2a148f9830503c2017424e80a1011612cc25a84b9049247d402386c52a161f32110c109027a2a9c3b184b7044202f409c422184420acc69942218ec612d417c813d150a03041c088f30b8a4fd411482210f9a01642b4849d0cee0924023476385fa04f49b680851a661d8c09e8a85018215942e2536d827a2a9c05e81cc8ec704f4553872b017a1d8c92881390b321e223b1c13d05fa0e049fa91ab11e61cac0608d330b861d8c3c248f38aca2a121bcc2372a8e0de438788f2839b50240e691daa6b31a944ff4e57897252a2542caa70182395c39587250e5e02fc542925126b24dbc9b6867f05fe53ec35089fca6df17140f2867f05fe0be486b8fc726de29141df8a2ea6df0f341e18a1ea1af435c04053599f5a0bf49574a859cae1cbc392935915094db617c867e950b395c39780c108de02fc39286ef154e0c5c33f82f91ea6020c20d824f13ee2a1272bc1091cad297e5358a5f0bb6283a9b3c41726b70abc8554a858f0e2a1455c92b78eea3d6255ccab70f562ae2542c787000e3c845428d76955f482c3de87a7155d482e55b87c31559395e1c092b726ae105c553833b2416395a9aac60d03894ade9ab8417154e0e0419d82f921554ac617b90aaa48f46ac0998d32a4170bf485551db8832476a804c46b223e12cc25b9008a3eb1cfc20d8dbaa3e7105c3a0824d1b75476e09981a4849f106421d94091a6504cea8681328493092412751b7803e0a62127c24f0f99466e0a782a90ef62f028c7c0232a8945962d685ab14b12a9e20a8aa582124d5a542c2ad0ef62a4a540c2ad14ff1dec61e49fb93f629fc55285db155d29fe2eb85d5154d27ee5408a7f0ba62a124fcd14f13f6169c4fc514f93fe29742d48a68a27b1b3c78d4a8f86f22272546ca8f1526169c546511ba48e4eba11fc243047d441e3f387df0fc63db49b64a99828e2a62875c1132235437e0898f7ea18b15fc46d85fd21bd422e034919d220e5682817c4a9205d41160c08fb12ae540de9d780c8a05f48a443d4ff58d2a1a62783c77321493bee56e80809de705fc8c24ef1806222f2776c18928b13b9e7b792229dbf00ac8f992229db31aac9bf4e998072137c8ed41c5a34205340e24e6b820e5392733c4d9030246cc04780112b221fc2713c1890f15372626c886910da3db443a888f220a4d3c2ea84f29ac74b2c77c4ced85a24392619c225252908fe11f802092a30adc4a84c2384fe0bba608c503027a2392398c52326cd1a3e31c95ba8c9307fc8b382af29e212e4347864915b61c2439882308503)))) (q (q (ReplayFast.packedGroup 6 0xa6c8eb446d86360a245ea831704fe08ac14d8b2517ea52243178bfd05f62d243528503027a05a49f48b60867b2fd418b831d02122e8460880c8851322841448b8908162d84014870505360c6c18c80750fc63db48389187058a0cf2205cba70fb10a26103835506920c6c18c8b3905122ff4450846d16c222d45fa84931f3e2e244348031081522d6a15835506ae011c24c865723224ddc2a4867c88db22845fe8b39004a1c1414d831b063201c445a907117121f8c162803108d922d603a8b6091432ff43668c08912b2be45918afc902f0aa456a411f8dae047a3ecc2fb17f91ee65e18be48f4b23e4833477d8c02411a3a3c02300ea43eca7c46b3805e50aa352c317063a3e722e2c16f120111b67b6933288173db4599933286b328ec1d88a44867b3dd45fb424b8bda109c073879f0e02150a124c499232212e4345846b08da13f48a342478822034c42542218062136403a8be7220e475a0e2c031107902f6304860d1ce5015e1c0822100ae1d2405e8335038a092c0f0835d08990716086874903c203042e2822107d60fb421480ed05ee0cf412387470e821cfc5e98c6f16aa12fc0a681c518f20d6435886b31529091e19e8749044210dc08681e1066a02f406085c50492091c02b83e907d60f5c1f6842901da092c39f8aaf08162f3409f8133175d102e0388a8705562a3219ec7490442078419a80c10b8a092412380570e5e0fa41f583ed0e8e1bec39f840b0be62dbc5bf860d0d4a1df419e85ad16251a963528c1315551df63db87ab16411d262e28249048e08841f583ed021203044fc87470e7e2f346378c550c1e299c53487a514d51d1e11080bd066a015c125c72f07d20f5c18b824b1b76105c7f782952aa2192a2e2c2490b891ba6015901d08d11a963e187bd156d18a63b784d08493043402b82490702089c0f28b1704e20e04124822100ae089c0f28b17086e0bcc1f483d70aca15743978dbb0df61ba22aac5952a9509262b28221066a07942ae80570e5e0e048488249089a106420d86a50c52192c2a890088493088402b872f066a10dc6dd855504921a92389c4570c951ba614a864b097211aa352c2470cf919ee20b82f70899102e39786fb16ba0cd42f9439788160e5a315c70f0e8d17ce2fb864a86c329846b84247848e08841f4805701820cd42b483d706c21cbc1eb846b1fde192a123c22100ae1cbc39e80bd066a15541c0841713f6091a2aac45708ba192a1accaa30b4e2aca121c6d90dae3b8202bc0c100ad07362ff819481f303642ea81951032205c45088590a5e1ba41cc409f8286566202bc22107d60fa41c081cd00ae027c0f083d7089a105c542409f84420fa41f58057011612d40e6835908de0cd417f83210c55015e0e6805706b2088419a83eb07da0e04121809f29ea2a2204fc381039a088419a824300ae0d6423780f907d20fac1f6809f1aaa53d42aa409f81f2088419a835908de07340f0809f0702090c02b94f50c720fa41f583ed150e1a946ae860d160a118458a4555950e083c50a41cd80ae0d642378221017a03e41f483eb07ae0fb404185550cf6073438985f30d4a2972389cd3502864d642f9467b84420fac02b83ed13fa296c2d68a6e8aab155411083e907d6020c02b835908de0cd407c83ed1a8e027c6a5810d18fe124c54e8aff0b5a2c222aac22107d6015c1f681e513f1027e6a386391a81015e1ac846f044203e433d83e907d6015c04f80831ae235fc0868c8b0926294a04fc10d013d103e6c586d71afd027e0f08221017a03e433d83e907ae103c5b78555013d103e0f0822107d20fac1eb808b0972029c17b829480af0d642378221066a02f407c867b07d20fac1eb8381081e020c04584b5096e552c02b8c311e2e18ac385c6db1da918ae1ac8221086e0bfc6dd82490cf1015e04584b9096a020c0f080ed0c72396c75b8e171b7213640c0805719b2009c2498f0480af2fb402b8d3a881f35c431c8d58867b2c742d48b188487078402d82ff162d03e619e80f906b208841f483d7070202f419a867f00b60bfc121433d8cf608841f483eb07ae0fb419e81e5081e17cc05e83350e160734315470b93fe1a944fe462b8556504a2f9ca2f13e616b4512440f81f201c411083e907ae0fb41d785f3055619ec110833515a2103a2f9ca2d145628bc3db8aa0867b03e411083e907d60f5c1f683af067a2a1c5168a2b145e28a43dc85f30ef90cf611083eb07da27e419e45f3916a1c32207cb571d290cf61ac867b067a0aac2378ad1081d0cf607c835904420fac1eb83ed075e4d144fb8a5d0d4a29b452d8a430f721c2c3ab8ab5120623f44778857067a1d22207c2a51da903e611083ed07d60d642b3840f13f2155c39e867b07d20f5c19a846f0be6288c5138a2b145e287c5128a290e7613d438983110eae118407c8ea7112a18cc3ec45f384420cd405e80710cf60fa41eb8b57049647d46dd8419086e17cc3158ee8881f1cf411083e907ae02f42078555886e2a92207c10d03c201c405443598ad208841f583ed0aca2b3c4fc8359159e15542b28ad1044202f41f483eb010610dc33d83d707da0ebc12591f51b76103c1558b6e95a3088419a80bd07d210dc33d83d717da2a92567c35904420fa405e83d7086e0bfc77a8aa5849636ea546cbbf17e62cdc9aa8b5e86b308841f483eb07ae) (q (ReplayFast.packedGroup 6 0x112416e8ac9082e034c57581cd15da4fac1038279159a0ddc11b80f50ffe097a0e6c389075e03e4224841515de0ee44528ae082a70ebc3c340f98aae29e41c4874f0362295c0ed81d1078603e41d78153207e2bba0a9c3af1592034c54f831107760efc206811d15da2b845f382fd159a47ec1bb8aeb01ea08dc3fd8857048e1b9c1cd40f987861d3c2ab8a7914ae074456480d303ce2c1c0ed8a9f03620f2c003830f15da4bfc81f8aef081a047407c8153160603d42a48377018e2b3400d8225282a0a420a9c7fb0ffa205440881cd02a50c3e2ab8a790362295c0ed8a9f03a22b241e183cb01a60e24187836d01ea1fec3fe8843064e0c8c69c86e117ee2c2c20288588797034c1f683dd15da2bbc1b680f50ff61ff442b88430dc50f0e2ab8a7914ae074456480d303ce2c1c0ed8a9f03620e2458785ab07962bb41e183cd07ae2bbc206811d10250f361c48a5703b62a7c58783c303ce2c1c3de800687870ebc1e683c315c22bbc17e8415088d0f2e1b6871707963fa2202c44723f6101457585a7846e212a2abcbf50aae2bb407f80568aaf2fcc41c8acd06d6159c58383890ac211242ab8b01075e2c0c38e8327108e22649ca935f153e169c1f98b0e97e720e4566836b0ace2c1c20b8419082a2bac5648aef046e15842ab8bf316022c0ca02873b293d20e62b38b070712158433786690aae2c045858b0d16062ff441c844c97fb105c20c8aeb159239bca004bf785fe0bf4566820d15c12fd60f08a5697e7034c06c8a790aae2c0a5f3c3f718652f961c282f9088d1b8e19386e3073122969a98a5690b319bc56642cb85962b3441cc2ff14ad0b2e20b8415080a2bac11b8ae10d462b845758aef000e0b7458786cb0d420b2c58588390e4e21643c28755072d0b7e16f93fa9027204c81343478e760d1c452853290bb17fc2fe8e4890272174409815297ab48a4254923a89f313e41b2427ba7c609ea5e8c36d27f12f3600d9070978707847c14bbf81a64e62372c3bb0dc92ece00e80c4975f0df41f484468e9303ec3a4424d8e8209341b24bad8db6350a5d3c6bf049a1b125cfc029054e01d25cdc5750ada1d3ca514b89850a00647e54b838c1a51da5b9c743296d2dbe168952896bf2d7c6594b6180564df22c6c58d0ec217225afc6d719752d5e7b68683109e00347ca4b55858a2cfe15a90849673162c9484b338e861d042404b2fa6fa3dbc7ca4b25853a4aea1a5c34f069606b213ac275018d2c8620a841720e12c7620b8298962736a436d8da3003e2c4c69191970d9a36aa58cc6db1b452c5e1f082969627115c6d28b130075152e1b7854a962b1edc4dc4b1388ae369422c8da7091a36a2584c5790ee64832582cf9b00092bfe24390ba95fb09640128a3a95d3136443a937f00623db47c4806d004e52bc9c384670d6e5282573c4d309222422572cfbf05ea51aa571c60724412b5611b82e52a8d2b4e26c808f1b9e5032568c09b2b1909be252861904dd2b3e13b942500d202fc1154ab981320a1455bc2b3215d2ad627588692b822982559c285013a44d40884aaf87122ae2555c1610b1e39c494481ac954b01042508066954700c426c802709265062550c0b302ba16c254ec3a7059e2cba54ac75707312a361f784489513063c9a485831ecd2a1e9889348950b191caaf4a6d975a1fc2530c48d10d221b4983888f0bf64b3a52ec293052a08141d191be94b751ac058826a94a71a441d190e68a2f02d40bc83350a2e032a522cfb11151290e1d08297040a2c6a32ec17521291216022865d090908861108e029447495498d42218442288c6fd4a3b80624c6c3f78f94944f0aac8334a25806650b402842219c0628946558a27044234c41598d930d3a37fc24986cd1c124b2c346951919da37e47008e4b1f3e3a646e484eb1c0d08867018a251956289c6fe8023055a0882512ca25145a34c414292d105a21a3470095651bfe46c4a3784b3002e2e5c83895291c9528b6142809905dd289e2c38df90562289c69881750b26022c6ff8d93096612e424986cd1f3e3824434951923da3802513c5871bf200941558221844212447009519144b1b34704422197362e7c1108d9294471b747054a1f8ef646ea27bc06d09ed285620a83dd089127f62dc844e8e1f0dd438781b71fc64b124fdc44927da105409b48bb8e1e13d445d49f9884646924fbc42328e9240e11693ea91fb13d428640e987d64eaa071c0e901c523e61f6844691df035407b48b581aa13d42988fe501ed1ee61f391ac8223044401f803d29950446031806504e60442359cf6d10bd0c76247937e86371a0c2728888817700c48004059967e1ee419e805918a601ac01480bb1752051c2bf8da1230e317461f82ab116902ee5c6805918a60c645d29187178e30fc8c987e31eda1acc8828bd118ad016622b831b062e0c7488f8527254e032c02c80ba8d673db43599222916b13748e148a18af217f48dd4817a57e1bde7b7885e88170a2437b840a8fb33db49a446f797660a22205cc650d96102a236c13f030227c2205cda118b90cf619e8b670e061bdc18d8319062e0acc47f829105ee0bd48438be52b06164c3c4881701010cf65b990b905f50a262368b3917fa0a245ea8b89067a124c5ce8bf4867b102c2368bfd167200c45b082fb05122f5419e831b062e2c9432382530462) (ReplayFast.packedGroup 6 0x1b6c0908457003e03cc8cb80f481e7116436d812101e6026468683b90986007c1499197058a154c3668f9f1e7640646fb45538d9a3b221dcc6db056604821d9c3b312f20ee44c843b387660ec44ba437b87720ef44c140f38db603ca1a2c0cf0db6048400f91970d9a3a3212ec4b5010e0fbc042423b819e115c22c8e7b091a39da067c459019e09741bd823b0242154c1a286db1bd9154e68680971b0a12346be43458aa608ec1a245538aa608ec090837b04ba033c26184bb08b23cbc6c28f47012e345401386211d7a0964511462184ba033c1bd8d85012e345401384591e5e130c37387f10fe621ac3ef8467263618bc12986208dcf562c7ba462186f652546c2455380da08ec090825d019e12d422c84e50aa6012457e81ef01461fc43f987f910d61f7c43c86d518ce3cbc6318ebd1eee56547a04553847604841bd80cf0daa345404b8d8484770dec12e80cf08b2026c04e8d851a1a324469783cd004e119c3178f9f047635721bdc25d019e11641bd809d07cb343401d437b86f6097401580cf0986130425a801f097604842a984df00721b9c310813d03ba071c96f921d0fc63db47ba8ff9058a3d1c846829307ca461426084bb1c92392c0c785f51e891886373862106f6154c01c84df0242097401584c3098212d400f84bb003a1c3496f921d0fc605fc7b681351eea3fe472482c51e8e063c84682931e8a18642fa93d703d91c36373870d010231946348621003a531c8fe8f4109a2051c1d28e488e1b1b9c00e8151298e3d02373c6210aa604841bd825d003a18ac371813d22dd1b8e246802b08ca4c8c43482e3262518ae2468a4125bd1886038933d019d154e22c83451e5d151e1a28dec86f737b412e8071019e115c22c8345013a34345b143458db6048212ec25d0242115c36d8f1c8687130c25d91ec84bb116422b8f151e3a033c26184bb013602746bb8d031bb6124412e8ead0d9a0aaca6b8f2723da1f8a12ec4571e3a4b2c07ac6cd1e4d033e22b825d1bb6115c12e8f1d06860d1468180f51aee033c090837b1d5a09e401184591e2a30e461a80910fca01d41569527000d0dee22b825d1e3a0d0c07a8d7708b23c5426184bb0d9a0aaca6b8f270fc647b46ed4345819e44fc090425d819e048425a9267019e048412e8343081644fc22c8121007635f46978b7f003e32440138921079a119477e846706f63574317875504f208bc1a284d0879b11646be84c1097637245308d8e86f7048431c8d5d04f2245c31a863116f211641bd892d0aa6199c492892b09ea1b34310437b96f22df4315837911da22ec1e643458e561a7c497425d819e048422c80f51b0a00ec89f8d0c81eb033c079c121096a499a067c4b501e6033c7d98d84819f12d47d980f3019e00648818c90819f0d0c49080f30362033c12e8d5d04b2042448b80f5121d097625a8fb2819f081c1a189210362042448780f5122e0974067434388ae1164371834281e7115c22c86e70e8e03cc1a1cd0d1e2a124468140f38dce1d1c49081b1003e006400e94c70212243c07a891706860ddc0798d1b0ff6200c7e288f70e6a24b42b185530abe4f7c49289230bfa52e207ac6710ce619ac494892d12561c341bd86d511d623d446187d5201a0d1407a4343921e248400f8019003a116448b825d04b2033c75a8ec30686035407a87fb10063f1447b8735125a158c2af93df124617f43a6434389a6248400f8019003a2494971854d0a8e21dc9ef89230fca16a42a040cf921e116c00e845929b21e24496873511d623b447a890510861f5499c93ff01ea247449280cf0686034c18b87430a8e150c48a84d10b9a50dc3aa873712611d1e37381b108ae007c00c801d08b23c747978d151a1a47444908ebd0212243c3a389170f121ff412e892d27be1cd42a688f5124a1f549ff474784a619c43a3829b183a0f0a3fec90f08b6116448b825d0f1224b439a88f50faa22fc9ff80f50c26249406785cd0a851e2648b82dd003e00743a9855f0cda031c48d948b05d647ec48f46e78dc612a449046e3803246e2370cf6f20cd101622e845708b630dc61d877e8017003c0058f691eda10122dfc34f204116ae7b690c28aaf007409a83e5027514360cd90bc881b1fc4435846888133c0c7e5440583024f9a1e6cd2f1afa32448ec92f487971cf42b543c3855a001a1e0cd8b1a7e050c6a943bb819209d49f5439b85b21a3414c8293073a0b0a196c75f1c590c962df844e86471d7c1f989fc861f07fc15a832c85bf1d943c441cd81a61024425415389ea23bc44b850c81f30e2407c81cd02a62bac20b82f10899054e0e6815301f2155c53c838905be2b3411b82e5114a0ddc1f883ef07b20fa45878a9f15de2bb45e88841108a215c41a8a9504be2b2420c8a5717ee113216fc1cd01f2155c53c838905f219bc334844b089a2c2c58683d907d2106439c823d28022bbc5768ac9119a0db45df41cd95c2073433786a11615091e20b82f30899073652b855714f22b341c480f902a60734570867b15d60b7c12342cb8e2e0834165832485bf0ddc1f68aed041a0c8c165d2b505bd091e57086a3161d073622582cb0891054e1238a5705fa2b840e683af01f2155c53c838927da11245648415036606e45778a9f160e0f0458785bd02a5091e1d780f9089507361d780f90aae29e41c4844b27da))) (q (ReplayFast.packedGroup 6 0x20e600c8fd4902b1f244b548138ace0322408c3e5019d200e4018ecb086a39a2401c431086639823ffc44707bb0f743fec3f1052d1e464b887b712dd1e2639f875f09a11d362b480608e8f19bc115473793161edc4c6473585fa03ca386c0230922419c3f28090817b02f478b860f1ce91b9e26084b50ac2159c2e04621898613041c48bbd089116ae2d589d90f6e276a2d5c7bd0f8627aa2abc9bf0f7a270a2a3c9970f6a267a1f2c3e50f661f144f644518f661efc4f743e5937a1eac4dc43cd809624e213ac23b162a26ea11dc7c50f7e27aa07ac7c513b103ce49687b7125d033e1e6823b01ea09d407980cf08ae0f9422880a11231114615682ab000e161c75643e5879a0f9411d4405831248721e6c23b04ea007c88b80f31b221b346c2434384a64e9211dc0f30476048436d8d848477048407a827501e6033c15280a9123103d613a80f3019e117422b845901ea35f473d8f15047604841a183af079a3ad414e863912fe192c397872112ea152c4c043cd88b203d413a80f31afa033c73d823b0686007c1e0c27f274908ee22c80f301ea35f422b8f15019e188401d40f58782115c07980f51aee0f3413a84c3003e34bc01c823b1b16151c977423b81e603d41e08d2f08ae35dc24683cd0072540c6c7823b04ea130c25a801f24ba147c89c8cf881eb115c07a83cd1bb600e41e084d304ea130c00f810d080a3c84305845109e6151e4458f6d0f21114607980cf0916155a1a1c3c30685101622b925d01ea38e41e680191bb6151c90f40f5879a08ec1e0848d007603d409043cd8476001c07980cf1aa60f340a28e0b02a2497474343cd81e6033c6a983c108ae39dc3158dac8477033c00e840504764f3c743423b878203cc06784051aa608ec22b8e7717a60bec1e68221153236b2202c3c109a6033c07982fb08ae10146bb8b7f08a2362c977888d11160f344038f6d1a7e3d7c6974451803a4f3a202c01d279e0f042028e1d0056033c17d8c6f079a393c90f8df0880b0f0426980cf05f6115c00c801d187610141e68e39279e3c842bf84510a8f00a4a388eac88a3182c035845100e646ec294d30d0fc50d0e0908275019e0d0c00343c181e6361422b8f1d04ea130c00f8ded07824cd42d587e2878303cc6c284571e3a033c741802b1bda487c7248c6518d20f041e6c01d021a057c1d291fd09a10f0607983c31b090d0e2258a08848f0e141234275868603cc2a38d8b08b235f40678d530a520f3400e83c11b0a4bbc13a888f01da04343ef8dd319210f062818529068603cc2a38d8b08b235f45bf8b7b019e354c1e68d850c164bbc292888d09a2424c1d28d3f07823c022a3c3cd02f20f3422e845b01e60d0c5bf8b7b0efe130425a903a868714a41e6829b098212d422e845b08b20d0c6268c4f1bca3cbc26c85471e6a1dfc37390330bf64042373c4590a52343406780f30c43122c08685578032293a2a3c4590686379479784d9189e3134310829b0a524cd43f2888d0fd2207c3f18f691eda0f3400c940d029a182c2a38f5f0916343479c8e410aae05fc0d081a324b607022a3c621029a11641a18de5053614a499a87e9103e0f3400e81890c02177493481c11c82140c076946286870f341588621053614a499a87e31eda00ac1e681210a8e487c8828ff902fe155c7298e49091a0d0a2abc4c10aad188614d80cf0c423a0a294c3cd080a115c3868dda880b115c0798d771876033c73b8c37096a053409f86e71e4238e426884050a523092386c45908ae3c5401c84df01e635dc0678e77079a130400e82b51d5a00a490f921d219a38e2373c45701e635dc0678e77098612d425d813d027e430471c46b19eda21d4814465f80723b7a322d4b11c7116c6122865e8a3b24ac3588930879b0a6c079845708b216c431080f502420f346be8f1507cb0f9401d848b17110f362d880cf01e60a6c31080f50242115c00c83cd1aee376c53986fd1a050f3614d80cf01e6188417d84c3098212d400f84bb091a55945bf8d2f00720f34a818d8f1dfa1b346ae8d9104f247b474c888b0f2a50349a584d11b1617ec322851d0b821cac117462181e6033c22b84591aa639ec73b823b294a2c4a1f2c45907c916c60798d8508ae3c740678e8301ea048401d80cf1d0603d409084571e3a116400c848b245a343207ac00701e6033c16e842f0896029448f40f3819e130400e80f31d0631a463285b101ea0484310807b0572001c225842f128205040a78e491e8204e431185292805188625a808b02ea03d409080f3019e3a0c003844b085e0a8c4bc40f581e603d42d88ded08b23cbc261801f01323454686802705660a4c16282f51eea1fc44358f9f08ce555475e45b1896a021c15984b5010a021c07980cf1d0604849ec891f085e4cda2a9c3e7052d0ee63f885b10fe50d1692c89ae81eb03cc22b8f1c81e71b6c09084b508ae0d140798fa9257202641dc817702ba03d21dcc3b9000e1b6c09084b501e64ae47d48099057a0d1422c86210aa61b9c0ae8d0d281a223c3ef888d10d6424c44584d922a6390465d8bb717764e2c57446e78c1604f46f290f325de05744468d9f21264c0a310c6db024212d407981772571154e22c8d0d0982007c25d8f351be2346c01c80272a063d2c13c8a6123ca08b21dcc4b50cba03ca07acd031bb63c84ac28e3881e7) (q (ReplayFast.packedGroup 6 0x8bc4ee87af13b108be3e387b513d90846193821102e60cb4128820f0b7a08ac06784c308ae12ec40a86690d7e26020b9c73d041e094422e845708b605cc5e7877e84230c9c38f8251041e16f4117862f0456033c22b82110e062f6c3c283fb1149084638f873d08ba115c22d877f09a20cb43b2854704223a6c1d889a50f6a26aa193c22f0aa6267438d822b06d2083c2ce8251019e117422d85c90b76272c228854f13a213d4284889b0fae1d3c7e689a907620c9a2e4c903019d154e194822a845f08ac107825103aa033c00e822f04ea08a44f087c113aa16ec409422f88ba115c2de822f118a27543e389de845f08a43e489d484570754067845d08ae08ac117864b04521c9c13a422f83aa08bc4da433f8f5a26f2117c20f04a20754067833f0986117400f845b0b7a26cc3d887c3137a26e438f832d1f9a1722115c251003e08ac117855307f20fec118422f845e154e0ea822b136a0cfe34f89ba845f083c12881d5019e16f44d987b10f8626f419689b88457083c12881d5019e08ac11785bd0e4e1e144d9875f05cf1ec44de422f83aa033c22b801908b209d433786e7067e2592115c25104560fec15d81d5019e115c22c86d9108a225c768422b84a20754261822f045608ee1f090e68457033c00f822b0cde09d2117c4c307ce439a107c2510476130c0ea820f05ce26ea107c457019e08bc3878553256e07543a48229136a21644b28211041e24ca42cc6690ce626dc4d687bd10b124ce4bc83f5132108be067877103aa09d4067855308ae4adc3b881d50986007c3de89b30a9e26c411788fd87ea2c5a117c1d5019e007c47e8845135a19cc11748fd803e225c23a822f0cd226da11dc32904751d2606787710e6b075413a470f8ee63a9a2a9c45708b21dcc78943298f7e033a11dc4c304760944173c78707f6007c2a9423b85ce08ec06742e784a21c3c17380bf019e00743e489db0ace156c1dd422988ba115c3a440bf819e117422b845b003202fc114866f0e4226744b8866d08a23f343e482eb1352276c1d88567079a019c67782bb19c102fe10389e1017e267438d822513b6156c4e5856712720ca442388990a9e23f44e842258f92033a05fc0cf044a02fc4b880c306e2272c38c873512071f244ed47359272158c2a783cd02a62742173c70f13061cd417387bb8d422782173c2071306033c22e845b0cde1984390897113ce11441b882e704721ce47e687c904be26a44ed882f0622101c2b3854f109624e406a89d08e6b117422b87350e931c8432547358e1e278435089828e1f0944261801f0f0e1c7c3c187650b930fec14b437588ba115c325866f277d09460ea80cf128209441ba894b0b921f043da894d129e1c7c96445c986ea252c4a485c78ace00742e0c55b018d0dd612881d51282033c1ba87bb0f8e1ebc4a68949129e1e1c9648f71075e1ca4395893d128a24fc38789330b8218742e685e320fa251a2e0c94903c62442128c1d51282033c12887c5129509460ea8941019e09443e4894884a307544a08251003a16e42b380c684a3033c26084b50b8e25342e487bb0ab6252a0eaca090e6a09440ef801d0b82106c0f281d52216111a0eac73504a2077c00e84c103aa04d450485c11c96130c00f82990e6a09440ef801d0982075409a8a090b82392c261801f05e20a5a2e0c73504a228242e0861b0f0d170639a825103be00740f28a09019e115c2e092b713de1eac063855b13d517060ef84b503ce13042e4855b01e509463a485c104a2282406784570f0e4adc4ed87b113dd1d2639a816d0e91170639a87491412033c2d5816d0f0d0946067845713021cd4504902d05ba102c1968389083612d43a481db03b2072406784c108ae09442a485c1256e24ba128c73f0982007c00c84bb003a17c40758fd706ca3d4c128474994121cd40678457003a240c4c088d514820df43a491f12596111a481c4c314121cd400e81e1018a0df48fe8317019e115c00f84bb14461cfc20d84d12142111c3af82fd05ee16ac4c091691205288e1be80cf08ae260450488d5088e12ec5cb4a098e6a2824261801f291e288c520c91d0e69288e261801f11dd28261f483ef07e225d6067801d018a032c0f285610b5525be261801f07b91cd64b780cf0986115c00f898111aa1cd41c489748e6b033c22b8981098625bc00f8b6f019e115c4c088d50976130c39a896f003e006400e878714820bf417886c524fe185449687c327bd1cd64b780cf0986115c00f873506fa260446a897596de112239ac0cf12ea25bc39a8a4091ab130c25d8417882e23524bac97512de033c22b83891302288c5044a41819e115c50489809447130c25d8a8d05e22352504c96f13fb007c88b498b85fa23da4c0c6d70d963c6a4bac0cf176600740658561120a16aa3b1c4b50ec525be00e844b12de4f641f483d912ea442422649758986007c58e496f8986007c4b7844d082e0a4a4b7c44b06fa0e1c261801f003a2d4414b496b93061edc4c048ed896a23b248ec01d1ef5246e2f38fe0920b0074062855d019523de33d829291df0f5c14b48ed8116076c04348bb84ea033a19fc8450cda24d444b8067009633ea133c11d1c510986133833f04c12296aa0820d041e266244bc9bb019e09d433087bd136e21664d984750a9e26c2422c9ad0cda09d21e6c3cd1385) (ReplayFast.packedGroup 6 0x3e40678061041a03ce02480a701e5083607c81df019e094413a841b00c211341be899b0e2e116422e86bd13ca0e143c88239070e24dc1b3844b075e16fc00e8263041a25ac9ec83d91296269c3ab8bd11082215c1cc91db12b508de07c81df019e094413a841b00c211341be899b070e24dc1c2879106ce112c1d782e5046e099412e883085970bf414942758f6e27b212ec84317a108ae17580be81f30b9c2ad81df07121cf40308251017e03e4310844906a6106c26887210ac6093a07cc2e70ac603e2109c8a512da258c109896081f30b9c2ad81df04a202fc115827501f2093c4e6899f0cde19842a7856712e627a44e9893b06d60ca2115c3af05ce156c0ef838900c202fc20d8fed05f208ac3b1825d00f64b1c33d832704520b2a115c06103be0b9c1c48fed017e0be4115855b067e0da417882eb05ce077c20d872106ea4b1c2e34369860a0aec11482ea867f018405042cb867e0da4230897b130a259c1658992845700641154369931225b44bf82cb13310cfe4b4898712fa0b2c4ca42f98ab602fc33782ff05d724a4490846112450b9e067806103be09442a383890836112417385610e460bac22d845d1f9a130c00f801d018a2a3414b42eb88b611743918fcd0986007c1f4829685cf033c173855700c2077c1c482510a8e3fb420d8449003e0bac11482bb0cde4e92175c0bf019e1ef40eac1d5138d0b9e2b481df0712157c03080cf04a2151c20d8449003a0b9c17583eb018d0bae3de899685cf0c7c17342cb86d60b2a0f2c18f0441078e9af8899108d077e45d823b017e033c3de89b30ab6153c2b38563135e26c449a89ad08c213d406a89b50cde198444b8965136e14c41bb82391146232441a86510da64ff2030c23b019e01841b4823b00c2101c030823b05d6156c0f1836c80c30bac03081df003a156c0f280c680c30bac128806106a6106c20a833f087226ac392899f077a55fa030c06105d60e2422384c3003e0be414b83db0986007c477897485f301841758389088e0fbc5d7897480c3018406782510a8e10ec17583890032007417c879d0f42154c2388fdc8aa7130425d819d280d0be626189fd05e246dc030c0cf04a2151c22082eb017e130400f80190976007422c8e4b1fc24a2c7b2819b1f4e445c09a82fd05f2076403085090cce155a2a3c7bd13b914263ba80810ee61234228c4931a0d101e0ee891e85d70bac3db80ce879b10541be83d7088d0ed62d580ce85d7033c11d89b9076a16aa128c0cf04a20baa1dac1e712590dc61be84151d8d0db600e80c6867f130c260835d082a18a2188c1e708990bae3d587a713d509463c680cf04a20bac2ad831104ea0cfc4ce80bf0a9e158c2b389d1138624e4230836d13c219bc33089710652279a13ac55b062e09d219fc7a7019d0ca6025847511690c463d389ca85d71e9c3d889da85cf007406442758e7a130c260801d0ace1c94268876f082a4b1c06342518476033c3d389ba8477033c11d878d08a108ee067842904ea0ca44f780cf08ba116c128866f0e4219844b88fcd13ce08ec1b882eb047226a439c854f0ace0c4420389d112720354425882f04ca158c1e64251865202fc06789e10476158c4e184610ab6272a127c9c513c611844e6422f884e3d72115c56700cd075623089d482e7084417340bf867e130c00f81d5076202fc1158786817f05cc05f813d098212d400e851f018e159c2e141d5819e093c228824f03aa033c4de89bb0f5208bc4d9424f83aa033c128824f137608bc1b4c7bd13650cfe0b980bf027a099e00e80cb0ac20312128c173017e04f438f875f0f1206ac3c1424f819e08bc11dc7bf120508be0b980bf027a171a0b9c1d5019e05cc13a41cf8982007409c891b026905ce0b98267076202fc0ea80cf039e083e1078786839f0c5c3958789003a04f426081390986007c11789bd13421eb44d985b9018e08ac1c089b3027a12d419d909508ae073c0f1824f1a8e050469a41e383c6247a0e7c4571c52359408e813f12a6073c734422f862e1cac3c4801d027a130409c84b508ae1ebc11789ab0b720ed40638381041e38a411d833b04a2257a133c0bf027a0074065851f017e04f400e80cb0e5207540678783120a1d7c117833f136508ee1da826682e702fc09e81d5019e00744dc823b02e616e406580cf017e07544dc823b0b720ec409e801d06d2031a1d8c72b0eca0f8c3c2436987021cac11d813d098212d422b801d0272269c1da820f067638a408e895b04a3073c4018e69257204fc6b2420f8986007c1154173819e02fc0ea89b9047604f4261801f0f0e05cc9a08765045624120b9c787017e130c00f81730eca083c115c3f7052d083e09e801d019505ce05f813d003a1e0c39580ca817f07540678251041e08ac05f82750b7a05cc11dc7c913b105ce06787c5045502fe0b9822b041e094406780bf0b7a0cb4108c7c90f66277205fc2110456094406780bf019e08ac22881730422083c12884c308ba115c22d87251f9a05b4a5e880282e708ac067825102e6084411d80bf864e1efc05f4327803e1d1c118423b84a20844261823a8423083c1288211064e05e49f54327842208ac1078251019e0da419385bd0e563ff411743698986007c47e43278e6a033a108c1d5019e084413a82110456083c12880cf0b7a03d63e480f4845f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83c128823b13160ef2107c085003a0cec83a873d062e117422d87250e121d94107433b810a130425a85610ace170c042873d062e117422d87250e121d7c067878707da05ca192d0fd0101030e03284b5014a029c9e082c104fe0c92042c0c3010a019422e8457019e094439383e50456079c19d82ff014e09fc325433b810a030c067822b00ca0f940f38251098612ec22c833b08960bdc362957704c90cee393845d08ae007c1f883ed10010c961fc93be85d700ac901424780720a9476f40c38186021440840c3810a019426184bb05d6079c33f80c3048e1b12175c085019e08ae2e4822b13d9047608e89dd090a257a08ec11d12b2174c4ab411d8bae176c4e740c38cfe151c33a408585d6030c042867f00ca08ec08e841b05fe0c42191cfd117690bae04283b4823b08ec1c2867e810b1d7c1759341019e047406187c501090bae08e8429042703d4067411d8e7e1d7c10e80c301f2084c08e8999132211844ca832305d6033a191c73f0ebe08741918904843b117422d821c85d71f0c4cb42138186021417585c6823b1d7c06180f9023a171c1a2841b019e1f0c0ea92d700ca079c18f857126ae0e1c1d783f105fe084c471411d86de1c4420582dd06a60d2418c80f90986007c067811d0ffa111a08ec3530ebe03d43cf8f710bc617344a989b101b21d2c44e88eb11ea26bc7e287d50a66157424780f71269030e061811d05d7033c0d4c6d90815030e06183b5035208ea117c6bd0525089617a82928353019420d81e700c227ac1b781a9135208bc9a990a113060dec112422f80c201940f3841b063e0ebc07983251ef208bc175895c864b115c5c093bf04fa09e422642eb86de11742e685e313a20364471889d040e272c39687128353018422e845b0ed63f347f0891b25ae1cb42e6895d13a241f44e540f380c201940f3841b05fa4f641ec8bc30b7e25340e789a9127203cc0d4895c818701844ce823b0e7e155c3b589a90e5e27ac22e845906fa0bac1d7833b2486081c113898312e219f41df82e90d7a25344c680c306f2272a175c37d08361cfc2ab876b13521d5439789eb00ca117422c80cf05d616ac35e81e70e6e113417f871312e20e5c103885b10662b52175c37d00ca033c2d581e7089a0bfc33e42259ff625c208ec7270f1103e608e89ad01f208944df411d81f226fc032801f003200741ad825d064a106c06782eb06320d2420589a3089a111c36e81d103b628f45d48955023a250a192c9c501f216ec4df425d84ba0192165c2f705950bae3c480cf0e3e1f0c4e0425d85ee097403240f985d6270407c89c50f56033a07cc0f905d6270403280cf0f8a26b417f81e7070a3fb2175c2eb138a01842ad89c30ace0c92175c0611386033c3d982eb135903e607c835b80c2270a07cc0f913820194261801f0ace033c2ad8325138a1ecc4d681e7071219ec50a8298864b1c7ca42878881f31d1433f8065019e01843e287ab138626b44e2872703ce106c3c4834908160b7422640859392270423089de80cb033c0428065003a03e448f87c5125a156c40940f981f20c5c3958789019e019448f87b31261087618b872b0e1108461e28976810b021406740f581ea26cc3e189b8810b0214493417382e608444d9408580ca1f2448f4065864a1884314837d088e0c9407c862906fa101c498862100ca248c06083dd043a244425a80850982116c25d845906b61064944854503d624542a185b90aa62492314c3dd043a2472310c96f01f10f7607c83250986007c1ee844a8b931ec43d589d8864b172419280cf0f62249a2e4c2dd081603e42e487290f1224c2192c0651246087407c85b9120a0fb43c3421d81f2087449385bb01f20fcc03289310ebe0c9449145c980ca248a2e3c7290f1114762478d1085d708742e3422b8f561f0c4ee4065845603e422e801f08b6006400e80cf00ca1cfc3af841b0a3a4f7c17587c30e121c7c496451d81f201947b8891525b2249406c841b24fe17343af873f0456117422d82eb0e121c7c547892c85d703e41a4840b05ba0ba422383f11231019605f80cf0456094c28184c30976116449885bb124e1eac496856700ca158c2a7890f05d62484492804b0cc21afc495851d163d16ee3d880ce8457140c07c891704560da449880cf017e1eac49686730cde0baa115c9170a062354115838501f2130c00f87fe8457130c25d82f30d861994335822a8b63123c2468ce48aaf117422d83172add154e2ed87cc8a8f117422c85b08483090493045318c723b4a11dc23b00c226ea128c06104a227ba258c6a30f75019600c874d00c912162ea89d288e335343bd8d44887706c453942e78d4a0b9a0b9c5fb02e50dd63908374801704fc0054439804e4d92203c41b11f10e1e1c38aa887df129439843e98f662c8a0e4c02b08cd03a60e480e8877b0e247f643998c2a23a21b5c4e909090da620d8fb480c31dc40304367862e232a048c02301210cfe011884886533a8c90d41fb86ba07ea193c06f0961035e84880d685f31a0c80242e7813a434a13acb5b15ad09968488e6c84c72d6c9e5423788aa4722106c14f289d077e5d28f0e81f324bc030c0cf0f6e0182079c1b3023a0882030c0cf01f2083439b81df046e03e403080f3019d077e07c892d041a077c12ec4c3003e0b2a106c0f903be083417b892c841b) (ReplayFast.packedGroup 6 0x396a1c2c25d070e54dc1c2439782ba408a1c2c387059633141c288ff0db632fa1c2ccc30db632fc1c28c9487134f342319556870f097404c82cb198a32541c2869d19850e163668ccd070a4b2c65e4385891a3bf41bf8dc919950dfe2468ab51df90df66e7862686f70434a2e43699f62222a17fc76d052d0bf628c915085970b2c012825d049e00cc269849106d20d141be837b05564afc06191d720621f8c3f3864d0dae094c2fd88750fbe4b8c027852b01da0bf4251913285fb1244269887525c614ac2fd82fb0946554c2b690911b5a3a1c31e82fd05fe50d218bcd47062e3bf21bec37b2aea0db21bdc6d71aa50de615582a91a890da61a282cb06d2093a1bac2bf02ea17da188c0250066115418843698d3a0da2188c88b044a222c18888750e7235b21b7c019045e484c725436986d20db42488efd156a372436b8e8a86db1b5c73b43698dae36b21adc741226d0d2615f933e868b1b3413d433b90ea1f7c971804f09464482191c64d1f4d0c5e55a8dc91a9d0c562ea92e286271244358888a862301b4012803309a6124422a888d1116223c7b688750fbe3dd48828d6d25c6014411e841101b2096c412885510322334327862510a64c042bf819485ff1e548df42fd80663db443a93331fd635b2165c6cd04ba2fbc965827b8dae3a3212ec6db023d09460a89112849f1b5c73d423b8a4645da118c0a113e508be2758b9684570554a04422586260c543e5422387ee4fd210ec18f09c6051c90e421382ee4abc2c7820e8423009c234420f803202cc09a9289035a0a348d141e79f720f8ca8841e18b623b6c2498ce283b70fdc9a141d78072137c8d98003243d075611c82e904bd073e1bf8227275d073600c87690ece1e7a0e3c373039a23720b9c4911f15047609f80f9a38e311207acfcb005e4872079c04109d24ec2074d3d50531033e14c83df0525030e6b6859f20cd02fe0118a24810b0aa477d406582960f22030c14d0809017e014921c803b1d0c1e54019817e006400e823a80bb134c967853f08f5007e01c88bc803b018400e8019003e27ac2af8019041d007e3a2801f003a156c2ac8084803b0064032805d0836007412e80c303ce017c188844b019e01844c1837d070a1e441d789eb1ff62672061c01d003f00641da401d80ba0194261801f0596106c032902d1786007202fc0f30895017600c8250803b007482a401980ba017c00c8173019d006600c83f300ca076c12e844a8033017c02e8019003a033c115855f0ad2031a02fc01d00be00642b28559018d017e02e80cf003216f403281dd0ac6017c26084bb0a9a18742fc80e907c9017e00c8565003a1564064405d8ebe01749a0873f043a006400e80c280bb03e402e873f0ebe087400f801901ea19c4118806500be12d40e38efb0146029c243808b02ae23b43dc811c838f0194261801f044904761d989a10422263a07cc01901ea19cc032805f00ba03e417f821281f3019425a80a3014e05bc04540f580ba1d7c00c8065023a03d438f87890f06102c99f82dd0952028a07ac05d0e7e1d7c10e93bf01ea130c22e801f08b203e208ec05d0e7e1d7c10e93bf01ea130c22e801f08b20cb407cc22f0ced03d622e8457118901763af801900ba1c7c196878307f6157c2b1822280bb006403280f901ea017402f811d07f6007439f875f043a031208ec73f0ebe087403284c308ba007c22c87850f0e1ca4393867721a21af403d82990446073c72540f581f21d7c03280a7014601ec07a81d106d23de49cb83f1210503d6067873f0ebe087448280f481f3033c39f875f043a0064032801d05ba0bf420580f50b8e030e2b280c88033075404280190ace00740e385c10109006600e808508b203e400c81c71a1a030c03281d704ce05cc0f081d1023a152406341d780ca130425d85f503a205ca00cc0c3010a006413d80670cde075c067808500ca156c0f3824e83af021400c827b00ce130c25d86690d7e0194061809d0e3e1cf40eb84d10eca007c22d8273019e05cc93090ee84f7044c06141d78186021407c845908160c8c08982dd06aa0d4c26180190976019c33486bf167507560e38085041e1c7c061873d01f2117422d84590ebe1e247e6821d06a6102c191927f05ba044c41c85cd0c3219a438281d507e240b20eac0cf036211640f6824b03aa273c4eb86db08ea30fa0eac7c9128224d44c889a10dca26c20e3c085041e1c7c06180f900ca006422c81db03ae077406781c70cde019c0b983230f11071e061806503ba071c0ed820f019e021438f80f9098212ec0b9878906a649fc2f8854903a9083e107823a845305ac9f5420f8982030c03281db03a2079c0f080850e7a03e400c84bb08b2018412889db12ba106c5d9831706da152413d89d10be2175413340c3810a083c03080c304a208ec1a4841b0712260c22483eb06ea12c2061c20f010a0194261801f068a030c1c488f6818708a406180cf06760212061c20f010a030c196835a81870fe4061435b819e05cc2de8786868b033c042806507f64d4c3c3832d0b7a05ca0eac1d50f920d121a4c06504a208ec17e83bc84cf099c24684931a11099e28e8f2a8453033c042823b0e3e06a43c4420f841e099a061c22906ea0aec061433b82e6156c127426784ce0212127c0f9068a1ecc127420f810a0194261801f0706)) (q (ReplayFast.packedGroup 6 0x167c36d81630616098497385bb05521dec2d8811e8b773bec1428099156e1b3477c4261849e167c01c8e6704c2387a2d8c0990b61098612780391cce02641428ab70d9a38da0b1c1631d220a1404c8ab70d9a3aaa0b1c0391cce182c024848d25de2924a81888d111605fc8498875269e16ec2de8099050a058cabf85b70682228c254883504c228622ded2ad1d2d16ee5168e0c8b7314ec9f1459f8db6167a2d5c6d71bb5167e2d5859e82c702640b145b18566469a2d5c3451b82026414286cd156e37622cfca2d1b5d14ce8d7817282c70afc0b18082861700e4305848d0a6600b49778a4900ba540c446888b030a21ac7b6887508ca3dd49a7830b28010b2e0b9824f05960f6a2c6c6db0ab90b2e8d782ca8acf1a34275840509750b2e36d82cb0d9a157476a8ab91e3d1576366803909a6123477e950310d23db443a91051eea00d42e5934f030e08f47aa88c7107511c658885f485973a5404c8285056642bc8514173849e0b2c23881730aba1a742b14565a42a4a049c545638dae340a2aec0390922306c715950302fe06cc34e8e11255a3aa20d9cae711163db47ba88751ada08f439c849109a64b8c44787df111a424c60d8185030e00e4a81806d0c161154012931b242e089412d81b31acd05ce1278471059605cc34e8c9c8a8f1dec83f44778e721cec23b417395ce222c43a8d6d0c9a151c0b9869d1b821b346ec82b305a23e9c67691bd097d151e34e8db289f7140c2db44718596093c2a3855d08e200e417d84912a0613ec36b86cd269617ec7a68f211e9602bc2b0c4eb2642418227dc4910072540c012806d09a61154445888f1eda21d411287df1eea00d49c98d6d25c64c6c39c823d04b6215446688a70a5e1bac27d84dd0c9d157601c82fb19b23a9c5f684912a063afc36680af1d81151e165869d1bad11c634e8cfe8597134c127848d08e2182c977888d111621ac7b68875059601b401c95030caa2b4c7ba80350b964d3c0bf8187047a1ce42a28efd0a8d0b2e127847125de223443582cb1dfa4bbc44787df111621d4446886b0c160b74a9186a9192e156e2468033004e44b46b680511182119a238c24f091a0f6c01c95030aa611c496786390d9a3bf42ad8d19156a345a2add27d037207122abc87925e9154e36b8ec287b71b5c6f842cb891a134c165860b25de2234445888f10d63db443a87df068a0f6c03680392a0619545698f75006a172c9a7817f030e08f439c85450a8f336c9568cac8a8b1154013912d270e0894919834087b721ac24684d308aa36bc64b8b87170a00cc013912d270e35b4028846701da140c282825705f251740818d94868b11c497742cb891a0b2c1a285450072540c1ed86db1dd10f6e1bf8544868b0f6c74a42cb868a0b2a238c88d10d63bf21a2c545007211c496783450a8e06e431c883c8a8f18e493e45458db6371229fc503021a5622299c48d25de00b481a451d8d621f6a28cc14f1705042ea3f836502165382268c42f2af9131e6af86dd1aed130e91292830a56140c0769588898343b410644bb89d64c7c7cc83f082e72b9c3768172896b1b446ed4471891a00e4a81802d09a62234445886b1eda21d42338465006a4d3c31d8fbc87b71b7476143c9829e050c6574381a8ba436c1c093f486f312346f780392a063d241bc8a490c1e3d321bcc17f03024ab4726410380de040a1a2cd190daa339a165cec10daa3a52127c2cb049d0c5e2758404859709741a292cb04ba0d1418b82cb06f2134c17d83ba870b01ac1c243bb894e0a14848958f021a3f2c1e48015005e0a6c8288329027a471443b438591421a54a114329894e0a14848958f2362148c0868fcb079212cc00a83bb1f4e45ec2b842cb84ba0d1496583170946447c1bc82cb197a0aac1a2825d062e4a7c19484b31f4d0ca6165825d062e0d14168868d166a0de4ab085230c5e19941c28cc128860ac419483db19d90e1666481510ef650ec61e4379862e2e741c28317059631fc17d834504ba134c02a8d4d16ba563c6a08d230072129c14295612362148c086946f096a0f2431784b3002a0de423883bb1f4e41441f785710c9a04f42fd852b11a221dc23e44b5856212c21d1c3a3052912c68d884b907911216252810d233a414223dc17f058a45f223ac4a3253e148cab0810d2a860bbc25984b9233a00f401f866501924c7c21291a888d30434a2d401980321632231c0191671117600c91a288b700644fc4459803253da071c01901c508fe00c823e81b7006406d445780324222226c0192425112600c904a888f00643b0440780324b0a202c01910a10fee00c923c87ef00647c943f18032131a010c01900410f060a382208183129c323827f078248e423780c1247d0f062538f7286db17ac0e64317862e0db41e043ed8be214ac29a847d0c9a19f48c086c287830c5c16583f107da123447083f705360a9465f8e5503fe0f021fbd59d16310fce13f80a505dd0fc61f8836daaca0db21f8c3ed0db63bec6d182ad2b390fb636d8e60862f0e146a48bad07da4b2c1f68d23062e35021f6c6cd1aa10faea1a8e8687cb04345a943e390d607221eec01721c10f2e1428f7e87930a142548fcb002e00fc1499117059e09943a9912e878b34cc88043bf857e020c13b895107c2421a1ded311239d0ed612980048767392c5cb4387a596) (q (ReplayFast.packedGroup 6 0xe142c544d189d6563c25185d2870b0f6c3668b9909460a1484882dd08160e142ea8e2e870b00a4268814d23260e143f1458b88e61d1c12743218556450c19043ed8dae347a190c02900ea1f8c7b6858b05f611cc127825d09a616ac90f9105064240c43078644864300a403a87e31eda44140bf8f75058a485421d803909161d342b187e310ea134c14283210e6a162430a84eb07d91d3601480750fc63db4882921f1302191239ac6d71e49162e39a858a8e970aac20845cb9eda142a208c039005201ac22a8075231e475c3f186b104b609547b68875044a3dd488285cb0822034c39c912a8e930b74205828521222aca39ac735257d162e3a4825d05ba102c014913f173216ac19dc0330c36134c47d851b0946190c31e801d0b16455c09e85410fc60cec3f34749892209743a3d13f17311cde22a87368e8b14ec2b647418b9e213a39bc84f10ea3b62398c7310fc51cd63f18f6d220a05fca71473189d600e47b688751f124414162817f0d8645ec89446dd8dba340a2e9c6c50d861e5432985d28e5b0544a7445bfa37e129c23795ad26f6451a2ccc5990b7d03a61d080e88e4b1b6c02e947c88f700e47b688751f1211ec88247238f2a1c6a172c2e523990b8e2398bd7049e008c248803909a60b8c38f84f30bf61f443f28be120ce1b9c17492f68e3f223444787e50fbe419c174905885c7189c2fe888b20623db41718f88820f041c38dd1bf17351c5e3bd91a68e27133493647118136055c8d5470f8f0e2ab2381c78713fd1bb636b8f268b7f0eac2df46e79eda21d406c46e589d6115c34682fe8da70e4467643698c16093a0fcc16f24c506361b4862681bf00e403784551dfa21a47b688750f9644147ba85cb03f207dc0c680de832b189c06cd1051eea172c9a78411047a03640ca88c710310ef603784d308aa3bf44348f6d10ea213c8828f750b961a140c6823d01bf3d5406f864e851b1fc443b934c83cf00e41de405d80ba309c36941cb9ce2188c059858f255e05dc7d684cd20d24ea40e581d3018a079c15b828d23de00841a680468da7017426681770da601740bb84cd212a1af402e46d3a12a1b4a35ec4cd27861af2369c47300e2058a35ec6170d47538c81c91608d3f2ad46e48ce88cf74b2c6ec4677a5963c7a338c2d119da392c25f405b82ea521c19a805b019919ae8f688688ccf534490c46518d0247b202ec07108e601740b4919f04b9191e9d48c488c770a8c0a48a928c5312342488cfe8c3f4e6c313459f897242522a3d2b71e411516a4e90948a03112c1a28a46898f133c226405d82c60174965825c8753132c226437981c64f8a130c4a910f506960ba838880bb058c12781a505f62e742cf82610d9a00e4733860b00da2dc45bb8b751aea34f424692ef14920174a81888d111605fc0c281871b1a02cc849886b1eda21d4a0885951eea4d3c98b823d0a5615146b58c8f0b6e151c13f85030afa14047c084a9021a427c30f94d924760ea438441a5849e41e436684c700720de473386290c7606945168ed6834b0b740d2463ba5de222c7b68f75058a182c524817f00721234a818e670c5209fc36d863b057a0264182463b9c4a4ab47774629807218a46808e370922306ca81817f255a3c8a314c60b007201b424692ef00ba2924a81888d11161ce40bf8185030e21ac7b688751eea4d3c11e854519724ab468e43798d9a0de478f44c7a65a1b34263455ba5120d921c4c2790711131e3058dd925de2234849855b194e1b6c6e3809920ba521c2638dd10afe151a2add2ef111e1f7c4458875111a21ac30582070db6156a263c15d1b39076e36b8f4c834b1b6c76b417386c60d740d2906482c7093c0b1817303b6131c312d1430ab916ee7b68875220a3dd40bf82c50be214ac8f5847c8acb13242b2455d8dae35da263c4c70c0a183c6ae86db06fe1574695437f86fe34ba263c48d259e2234445886b10ea3bf469280392a0629249a78d5b02fe14ac2c484eb0c2a17c20edc5db02e7058c0b984c705f6147c7d68177255e16ec15f80a709520434a3f818b2a42076c2a18e57154e15c42f5c73d0baf19a421292288b7705dc7d684cd24f2147c254810d28fe47e4a90854327d615c22c6c6d71d5915962c4845689a31b5c6fa44c7899a11d6346840682e7058c23a86cd0dae05ca23ac163049e11d4366858d091a00e4a81908f1d8911d6366848d1b7a00b431c942f211e37ca0c5c17703150d16268812108663bea0d9c34d08b105ce9328f2682c7093c2dd817302c617ac31081b305f611d42638625049e0d14786862905a206cc26982fb0aca175c90a87f310f20ca22ebc6d71b1d159601c8e67191a15942eb46299aca15946b946258d1a0fdc26784eb0d1a4c7c2ea830a898f00e473386d71a7d11d60b185bb02e617ac310824f068a131c05281b308ea1b6c64046218dae35722f5c1630bb71b345ac45d798fa2cac64182b1271d130e261801e8bab0b44316958f094e08bc3ca85d3a37e3f0c27586c30d8a19643308799022e15c42f185748b930434059815f20a1171e0bf85c1aac21644a0883ab228d16fe8828f7502fe0b142decbcd027516ee0b1853286530a140de83288b63029423a459f8d9a34b2299c6d71a5d0c2e36b8c9085971b34647417382c605ca130c6cd1b1105ce36b8d8a82c714cc12782cb02e6) (ReplayFast.packedGroup 6 0x1b6c64c40eb821203aa146c10928b5089e99185a9206503e6009825d224a0974239830f02020974ab2801300ba06c407c814d044d03e619d828d04ba0404ab2925d06421b5c0038e39055a03e219dc25d00260ceca0e41fb89d607ea19dc10104ba559414686d70c5e0f0c790860b187a3d643bd8546864309740809565002612d433d406580ca1f9444687e91f460ab4305890909160c82146c28d04b903ae0a8814701d50ca619a816b01890c46264844c844f052c09f813d021a089c1888ef724ba38a2188c10d0b02516c1b04227894a148c828823d1f86089c951430fa27e093a146d10f002509d628f9126847b148c08680cc84170e948df93f2839b0544abf41939b920722075ce1f28b63bea06dc33503fe1a3415a90e7061e4e8c9d0839d265e116c8978a5b01b6038c0754163a596004a05fc0bf2696222c7b68875220a17649a740bf8ba2173c05f41018e4a004c965810082471e5474c410b8a46530a080c05d0bb5037e2bf94c081b32e7400940c3884a073435f40bfa992441203ac10b0ab20402028ca6d2209004e02e80750c42004c12e807508e6058c05f80c30d9a06c416e805100ba34b436b837e81871b340618013017e11cc03a816304ba01742ae8619004a00cc24882dd0816017436b8d9116fe03643ed804f01da128c3168723045d036627595c281a3124428e401388e601d40b181b1017e030c188801304ba0b741c28051802600942488f9f10d23db443a910501b20ef409180de802701b401280330922134c22a8dc908ce004c7b68875044a09d47ba910526fe4b8c967819303221ce411e85d9111a223c42987df0d6e0144806825b1099004e24880251b92119c9c3871900da00cc22a87db1116374c02892cf0c4e096c105828d01a2004a188c0c300da02fc248847300ea058c0d8805d09a60ca419d8d87070a0c4427986091b1d0e1602e86d11b1d0cee05f847300ea058c36686d70922017419d86271b150cee03681b100ba0c446c5432980ea01743124315894615d213acf6d10ea0c5488240c380ea017429940bf84ba11cc03a816300ba44fc185407584ba559405f80c317ae097421d80750b1a450c6dc40c384ba01d405f858d2286030c63b81b105f6154c0a6860b03ae09d459b8cad2ac2164431786430c7a1c241d28a8119a109d60d882fb08e60a1413a93d305360a142519091096109d625181b105f61f8c7b68f750dae1b34162909109a23b22061d14304ea030c66d8ebf029a182c0eb8e192ac217243178a812afd030e8a186d70072540c2458ec3029a030a13ac1b105f6134c3668c9708e60eec6de411ba5da44ba061c0390362173426140bf80ea02fc19d825d05ba102c239824f02360f6c13a849108e6093c035825d05ba134c22a80c305360ab42a986cd0b561b5c34b8253287a0c0c1628f750fe23db43f28853111615042d084f2823711cc127825d05ba102c1ed8275092201ac12e82dd01860ca4156829b0b9a00e4239824f08aa3a8408d83851c2d030e0118491007201ac22a906701861f8c3f28739044a02421edd13f1f0d0cee03a8c7686531a5c30f42758922008c19d40bf88e6093c03a825d05ba2f645ee8db3017e3a9c13a8ea90652334c24880910fca31b4a0f8e10865311cc208824e84eb0ca403a8bdd17b20974269913f19a6124434d8626817f01d4239824f1b660ca414d807517be0974a9d844104ea38441ed8ea90822334c24886cd017e3aaa208d13f04b90f6e01c8455070b1a5c800432980ea2f745ec825d05ba1c3489f8cd286430534189c77b0b6e51e461e40bf8d1a02fa03ac25d05ba0e1403a84910e95046e2208f0d261205641d084ed08020ff4223872b0f0501d6155811b04ba0e14190831307b6182c0a6802900ea1f8c7b69215243e44140bf825d0652196c208946d05ba102c36b85c11975104665b8f0d2afe1decab48c3c865300a403a87e310ea104416e840b09a611cc194441189460a14848802900ea1f8c7b69215243e44140bf84110d9a0b7420586d70b82394a208c6cd0dae3d3a1edc58b005201d43f18f6d220a05fc7ba82c505ba102c1ed81db28da13421edc02900ea1f8c7b692150dae3d2a189c38502360974190831304ba11cc127802900ea1f8c7b6910502fe3dd416286f3020e44fc01480750fc601ac269845507b611047868f7d288650fc0fa8253109e1a4c7b143db87b61042083c68d0c5a128c16e840b28da041a208d13f07d90f6e3f48fa30bfa15e4128957e862711cc189824e820f1864275822f0d861e543cc8659020d0c4e89f858a817f13aca218253017d046e1c283210052097416e84d308e60f6c248843b049e104414d82a702360c4c27986270c1250f42b18f270b56094ca9845aba49a44440a386e70fb5158e248806b09a6115484d87e500e6168442986af0d563dd4807937e862701ac189831082370a9c239843b049e1244014806b09a63bdc2208f210da23c7c7868f7d288638d40fa8253249a2b6408d92ea87b709741c283210052017423992bf0d9a133c3f18f6d07b6093c90f92150dae3c9c792844d1c710f6e89f8562870b097419083db0709076e36681da87b70f6c2d592bf0922134c3f187e510ea22349bf84f30c4e1934304954d1be916ae95f849109a61f9444684f30c1255722c5c6d71a350e1612e83210b56)))) (q (q (ReplayFast.packedGroup 6 0x19c29184a71f8611ac09a8c651e8e198425984b90ea61094897462d8d9e148c2538fc308d631946348f470cde199425984b9026a10940884063aac2129c05280690d9e1884332852300c518ae5c68bc718a61386271806080c7129c031803d005e227c02a846b2b1212cc25c852b0e86038c383902f084a3a046f588bd1e7d089e0358db71bd6138490341dd828e089a09ac0550226129c7e185750ae231947a08c691b0a37b475e8f2f0c7a190c0ee81d309fe00e40148135043a3922270c4e115ed13fe00d84fe8c530a7c1528d568937132c04b849a8c4b192c33a8f850cf1188609086db1e89126e7f3849b2835187e88182ef002e00f41cd92288c231e2c307c7f90635182608283288c07139493a45f3828229f22c6d52d003616322ecc3e302963fc22eac6f720cd174e5cf8fa50e59134e0358f6d109e1abc81e433182da186c5d881090662134a05dc45301751746011802b19f90db625e836c81d7050c07545cf889a1b922c6c7010b1912d639f84b4877f129c3a442ff898a0bfa179c099077d090617982408b97147ca8445b98e862f521b3c4eb06cd16ae0368b568b533a8c52e45a1893a536a2cdc1750be5163637c8ff681af127406b42f98e720be22b1c2b115c90c6e036831a8abb2ee4324430386063cac2718ddc8a8711740d744519e52114478945338a2a477220ecfe1083a12fa297c24f1cf113fe27f80e381c6150a23fc47f0add127e020849f1fa50fae1f5852f0a6654d473f455383aa52ec6d4454789d201041db849f06d628fa2a0c5410f7e1f14538454194961edc526453789d20dac599851c87d70fac29b8e828a67181c2ff8e7c8a5f183ca1a86031d09147691390dd06c913ce5d38fdc89630dac25844ed9e3a4cd46c2433b86763b4a269c1eb2b9207ca268c52501990f1e059917318910ede3a1943286b302cc09a430d861a0d641db83c71469082e10580808987109c21186c4896b1ca47ed420b99be082c6bf4135a7de04d21f4caf9112a0fa43db8afa89634eb4913905e87d7502c1f544918062138c98d87ef1f1111de305949888e706dc0e344479bda3ec47a2443b82d63c2a208c777041a10cc0bf954f07a10f8e0c4814b04bd0f6e786957e878700bc94743bd8152187450d43bba51e010c9138f530ea62db21d9c50308c24924066438f806201821b0c10d06c10e1640e881b100e3db4982437f8012487207ec0fd06c901ee03d8a7c86c300a49f4821b0a0643c219dc1211dc2511c7714333876633b2190c0c7254a47a2187d12f00410c0e26a84d91bc103ee19a816b01f64c5203ac16b00e90ba60ce85b885cb052446d42e38e5e19fa15dc32f2a01097e303944c81d7137c01c80ea844f079c7d880032385082e0a48d3683cb03542258abb00f6281a0eac18903c904de09b83a721c507362e587e2836b149419980c8832b02cc0aa91f08327067c46f4163886a18340e1410b97c2464c1104101897a3bca07cc18f05f903ae0c082fc81b34b7452183a50b2a149437a83370b3602cc0af80ca804302cc01040d581020d1486c8e6481a31b4c093401982da042426485272a42186c995914900322b6a009c0d9002502fe084810a812302cc16e840b05760cd410594ff0c824b4a02ec2ad1df5004e080801301220cec36d80d520ce0ab436686d70242358c23980910922040436d80d50642034426986d70046150427981b5049e0484009844100ba1f6c7b68f75058a09e41c7405d80ba024424881010db60354833832101a2134c36b80230a8213cc0da81210d2e0a6c019859d00d6004c103845520b2013c129837706060b147ba87f10fe6214c43c80bf26fe075430888bf106d035608080910db6008c019849100d6004c10384d308aa1f8c3f387e510ea1f7c44692e326fe416402786cd09e60ddc11c80d504be20bc4618fc50c9e1bac34287410a5d03460809067004600cc248806b0026081c26984551116223c7b68875044a1f7c23b92f0812303e4048836102c603e40488ce101f21b74048c0f90202559467581010122559424680f92b3a1b6c350869f03910246080848d01f200ec187405d80260dfc1de805d01221c2c36686768123024436a80d081230404ab284910026081c6028c032b3a024435083e281a3124401c810115461b8c38f959d03924b3c1748f090fb653e202ec3bd09220dfc080801309a64aa4113813d028e073402e82bb143a1f6c3ef80d11eda21d4447819480bb0dfc1de8227027a064c239849109a60404954824f01f2004c02e80a305c603aa0e6c10106fe0ef40e6822685c71b541714227892204042a0838505ca49320c9c49109a60404954862b1532089c1dd86cd0d42064c37343bd81f204041de8cff0c5200ec07c86db19cd0ef607c837f077a340c1e186d11a010f0e07c83bd00260f0c9658ce087870ef407c86dc877b0404ab281010c560eec7b6910502fe03e42468a9916be11cc70e824f02a2004ca6e8adc87771234080886911164e142d492ce86ff0cec6eb810106fe124419d825d05ba004c26984732552093c1c28151028e372c1468d96870b04040118033092201ac009820709a615043f187e70fca21d43ef888d25c64dfc82c804f0c4e08e41bb80d504be20bc4618fc50a5e1bac2bd87370c9d0dfe19d80f919390d863668d0086770974ab28100861f) (ReplayFast.packedGroup 6 0x167414782e90c32158427581130d1a08a425291b10a460fbc25b8b4903260bfc1b2932f2476091436142ff87060e2c2044229851e18642b084cf04520bfc0b586a501b50bfe14784cf045207fc2758457283e4a6417f829b05160b1478e8f2f1b0a0bac6f6428b8d1a406a114c3170d1a0ba430c8561022608a40b586a506da12ec145820505264cbc21f832f0f06100a1b6c33709a10a2e114816b0d4a0c5c34682e90c32158425d820507360db4145932f087e0cbc1ff436d89d6115c34686191fde1b141ec836d200508a618b868d0c32044c16187050b9e006c10284bb0a4a47f49b1822907191246014875a8893136497944139b86063c711435998d601da1abc161026d0d5629580f28127138c30085792716024c45486832b45024e0c485792716053c45488b31eda221cad18821244600d404985df0d0e070c01b92d50826242a176c09702d204148458082851f007c0904135855604d480a41f382d607ca13ec4930fa107de2bc85fd03b906be41190d482cf288457f8a168187059c2c780c280674ca40d7401f8db600cc00f8f1c83cb4dac3f19318830732540c18c9283230754047401f8db6007a0adc49f1af9030e0b28e70803f37b4061815b014e007c3108e831a2a41ec3f887e521aa3eb46c24165a5124acca2d415b8186007c3108e831bda06240ad81910c8205ec040844b01aa05940f2419182b618840618ded1d0602946c282a51dbe00bca83415b8c42007c0618ded1d06062475e829f02b636149e18081089603540c881e5834e39240f285f28323084c00f415b853e197c367862d1e5d04de7db928928fe06b2061c6211bda064400f861b026e13340b89095099a345401884531d7a45d42458d0d0d9e3d1c7a8865709d20a3c72490010d02030a09bcded1a2a028c6c282a50baa05fc0c78e4902b6163c82b8136838f0d5c1aa80470891064600f862120d231946348d851bda00ac9be87e31eda1b3c7a3868d25a23cbc01c9105239e05fc724911d20ae186c08984a902b6163c9d4859900364a8c84085d70151007e36d8033003e3c72054c57506b215ca00fcf411bda007c13e80a70c4202a40c88453038e136c74141c7998e018ca4380808323029c271857908a61244013803109ee136c5e28bc91cb23a04250829f0c7245d412c868d09d2195c82d848b0d7e0b148c8878d1f1214ac3f887f70fe61fd4414883f0fbe22e410c82ed042e17840fb8191038d136e271806d0af241ec03181890fe2020442982b925ce069c34b8a008943396460a852e8923335c663829f00c6062404082b925ce069c500427d9bda124426d86210af2007c0548d1509ee28147a3849d01ae09f4250449189b618842bc801f0152345427b8f471a1a42cc162849089ef114c30781ee892300c401384e31f121244ac987f089b71b3c01980a9003e345475e8f47182a45d43468f2f0916416c32b84e9251e0dac16c86bf002a05a4084879f23fa1bfc312430da3d2220a00fc0331e3a0c3400f422788a6089a250d0b305b214da186d2d129f9089e3078e26803f3d0400f8f2e82231974a3580db0972483a00fc621022237b401c806d09b615e422984a91d06180400f92230a561fc484988530d2a14fc2d741118152025c089959b022602a404b86210af2114c6328c691bda3af411386391e8e4e9c04095050f0e29bc25490df0222227c33281cf16421074186435989fa038a054c6db01523612113c60f1ff102a67a082a509424cd43f687e300d6114c2a582270c4213dc256868301520fcc052802b06b23abc6ee852f11c20184245802f20150d6605282a506b22e345c8861f1bd50d66052802b00723b7c3158e811796187a054c4a10c420a9499a822708a601ac3f187ed09ee1f9c436854b06b202a42a98ebc86b30a9499a86830fc63db47978c6518d237b40548f4711e244140598155022605fca6c83588a9736147a084a10c420a9499a822708a601ac3f187ed09ee1a4c68687ce89ef15e4a118303111112860198f1c893f4b446c842278db613dc02080330c42127c2a584a125a2515c31493350fc61f9c43694ab044e0294805422788a615e411384e30b5653cc75d8e470aa741dc441454ba5a244f224fc4f70082128413f8f73093e029227bc0330c42361478e85d126fa1f8c2a58d150af21b3c7b684531bda138c81e84f7058a1a0482d8f468a973db46878de70d9e138c81e91231e7d111e271838f80460e3a019c6db00650fd69448646877b05ac8294223a19e483a0eec151273a0942054cd851e5e3d046f681dd1c91018e0c490c880671a7401980630c42361468a90d50fc63db4a7e8c6918ca13a432b8249183e37b2019c03300c6450c29181091e82361468a916b21aa39243f18147088d00ce5ce85232ac2018c8a180330c52128c31780a9198e352c72c90d5164a09643f580ed105a1912054c0a90c421804111866f0c920ef2111d29f0c42180425b82230c3a28a2111c2c3075e4b742a981a7141628442a58a03065e088c1fa8a130b5a27c2324cd1504b23af2019c629094635fc7948eb71a1e435401982590fd61f9c41687df042e03b4ab085230c5e1916ac4800509fe43c2031d1af00c5190614d82a3267e0202031cb9d0d9e018c316d2d11e8d130e36184c31fb104d60078f6280c7043436784a70c42018c316909121be)) (q (ReplayFast.packedGroup 6 0x714a818eb284fb004c249837d2a32093c32a81c51c25087e0ed83e5000e087c00995191bbd087e01880130926102c10f8e0504fa17141c39503071a3cc213ec1c50dae3a1a10fc40b2596087c13e437d89b2009c24992ad02fe4d7485380ed0fe24a84a2e427d8026126c0e295191d61071626c84930c723e7c0e2886910da3db44478be2843f026c568816904fa124c0098f9f1d622fb410f427d89b2009c249886d10d6223c3ac827c83b7076c3668e2e83b7076c1f28007092600c470285d10d9a175c744837d0c4e174c11045d78062124c32a940d2a0639442e9c88d1542223a2e8c00707ca076c70285d30bae1b3424985d104f2009c24994968baf1b342498e5d2b0a306cad28e1a8ba71b342498f9f0ba321b436b888f281a3a322e2ce5b2a063afa1f2c0072aea004c2e2951907c9171e29c85f88b8b001caba85da8a2f294c9b0851728a50c563a98314800f001c08f45ad8d9a329a1ffc6cd1a3109260c091df24e9001e2d683ff0b5a001c20591430492004c2e0c6d71e6916b62d686cd0dd916be94685af050116e630a93bc8b5f005481545ad800e16b48a180130d9a3cca2d6c007202e076a293ca87002240021e6c4c90a4e4a1a0f4c155021208ac0f483cd288916ae0a7814904410df61be9348800f001c08f45538b9a0fa636b828e800f001c1f4855281271b5c0494553802624322a5c6cd1a1512663f288072906464a1f4c3e9000e102c36682490a2107de15681f6830707540c1411382b2110415883a109320ff439587830d22044a2a0c77b0e05001e36680068a7f08141494521a7de461224cc15928a9067624c84e726f214e430c8b33008a06740cf8e6b0a3913f63c68b9689db005c7be4091a28e5582003c3e90d3a0244276800716b20c4c01180310dae503c084852322d63d3c10e8e528627004c36b8f3a833b139c30c853922964104adc4007a59613f404883130046004c018819d0a421b5c79c821d03ee001c7204521855a0aac74e8eb31e1a0874709419d8946102c2758619020f0b4434686c9020e2e5c0ce84c30bda045608a94e4800f3c340034513828e46ea27ec69d081613be009824907c913b61f484ed1c5d077615681dc89db0c4c26dc013195109ee1298b5281231a74205809109b609ec01884d9002656142768d7b1c7e312c011838f029a3cdc2e3921c89db5614305803109b22d64011838f25520534245921d0dae05fc729843f24e6148cab084b7248a18bc98b8ec52afe0aac53f44db812200c426c869d0026102c189824f2b0a1344011838f234205343f1921d0dae3db40bf903d058a0d6c72085c11e71134600983e58dae35f2048c69d012215fc1f28d2d1b56008c0a384d087cb1a74048857f00260c4c69383690046051c1f244d18c1646ec3b98df687cb46ec3b98de48627102c124c4e9092e2ccc32b8249084a0eea048c01307ca34b46ce8dab1bc6182c8d0814d0fd23e8c24c80911b7a0aac26883131ba1134669682ab02be0ac41184091972a024492284fb1ba10f9600995191a4e093c1b48d99234205343f48fa3259636d415584d10ef60f942db8c3d2552140c98544d180263c346e6412f856633b4936812f08ad127e8ac849e897f3064946443f89ce10fa25dc4b724bd12862bc95a2893f13a420e849d1665126ea8c824e883b195c274928f0776005416a841d084a12fc262937488f74ee4aac444993023c9a21fd14d2519102635a8a308807139c24e8b33043d0fa636683e887ff004ca8c83d887d3004c1ec95190dd90f96277911487b31b5c78a43b5a7ba4b021c6c27901ad016e19a817500b648d2088c1ff0e0a04421bfc02d0fa505960b2931684971dec114c639110608a443884af28bd08a645788828447105420c941083e316548b641d989aa1122089d2e523c1025e7cf930710d102060408b9d0445020611482230102025c83485c50f0e2bd424d84a521d6235c3378113203e1502089c4a511ae025c875866f02262dcc2b981d907d2092c0f841d995ea076404b8fab0b8a462425290eb0a42144c44f941517ca0d4c20a90ee810308a436b822300aa08a411183d91d2635841bf82ab253202047b092be86ff088c02a83d91db60f641118dc30072137c25281130452358474982ab18020a2495f87eb0fc620b47b686cb1f123b94162958f01021864275847b0d861e54329871a81033b8477185d301021294089852302d608f47e180c7063e18bc1da92a28447088c36b822886771b346e342eda65e2cfa111c223012e4e9c11184a905d9088e1ec833b02d604147698d6104460dfc2018e92844704140b5836d18020a2414d82ab1d2607fc30483e501b602d4111433b87b23b4c6e182290d963b949688edb1ac2017499a87e31eda44147ba817f058a0cec30d915f17620e3439588e68677358402e80810676507c1ff43318662495a201d3350fce21b43f5882d11c2220c24583218a060c821ffc4eb05150f6636c822887372d54175438d82262d1a1c5c787074a1e0a1bfc1132026005430442ff8aea15b43a9853b0b7108a6114812085d3051c80a800306fd08a636d8228848b05fc8cc422984520a3c8348f41012e507c0b48e49274e02043c39505029227fa0f9c10503e508a611494fd024108a63468229051e4a640908f411e5e36146f682a500aa137c39884ec8453) (q (ReplayFast.packedGroup 6 0x16e15b805a8617001c51680072532134217fd13f000d09f637786fb0c963bd2082c2dd081604120d2c4a909d6162430a90611f4e08bc32c86530f2a1e647ff811705fd019636d8065023d046e0ff82b70b9d041604e844129ce05ac082819f0236472a032c06504fa3df41018017060e001c02c84a7050a4244a394065834a019217dc53d06150196009831305f6001c13e92cb064e37346da8151268e0efc3f4824f06d23e8c88a8064864f0c4c7e382fb09b209f40038065077e093a189c013000e01542e0430b920e151a08dc01502350c1e158839d19d90bee003805904fa49ac27742cba27e020213ec6cd034a0c4a10fc43d25b506960ec81a4841f28cc04041d9800e0104142946f000d06961f49299000d06360b793c083070b149e2409382de0ae4a4d808a806f2a1447891be800f00dc36d8006806f1b6c01b811f03060d240494183831a060c2c5418d8db6076408f827d059600dc10782bf043e0694246818d05f613640c184531e1a465c16892cb19da546465881f504060d6c1c8839d1a1233547338143005a00247d88327218a05d491b88270d2e0eca165c183031a1b5c667427d8d9a060c288421f8db6087c08f81a52a321b5c686421f806e083c0d2848d091606340ec81830d9a33346858793005e399c9738cb8834b1b6c0d28037023e06340ec81831e1a126c965940d0caa2234a768cac834b00dc107811f031a07640c186cd199a5034446886b1f3e069466e418d8db60632107c6db0125076636d8183023e087c0c185ac838b00ac0358453029a464c2bc85291141024e0098183012624320b6c61b02da3f0428f8109018e07ac826801b0832150a0c1c6db0389045600a802f245e41b2049c18d006e047c0e280070816024c08a95190595045605081150076122c0ec865b07da18142748b3308a63d4432b841d232200bc0d38183077614ac50782d5086e10942a78307140e1a04508829b23c61f1476f8d9e83b31b3424d8ccc8127063401b811f038a001c0499159059600ec24585ae8127063401b811f038a001c205809303b245641ff41d989161e4c00b8f7d09161e4c017804503b231fc63d8e6718f90766229802b02161f8c7b681d90b5a136460b83ac83b333349878220808b1e4c022801509ce2ccc2aa815f073e413c28e4093a2b2024a0c6c037023e4e040c6411589b21354652409380760e1c647406f822a54e201bc11f01264da400981c5121a00dc107811f0816127a01bc013038a152c0e2952b038a0b2c00381c504fa01bca1c85ad03b2052c96f87e30fd23db440f80350d9a2d345a58d1d0c0a06249119451264e00dc216842b225509f6107809302c202ccacf91e10f3a16e210fc0130b45083e08f809326d2004c037811f038a001c107821f2a32093c6588c87193e1774684421f80260714486809300de047c0e28007043e0c2a107c013038a152c03781c5000e0e9c165957f08a60d2c107827d075b1b3465c43a7800e071408f806f0126087c165438da9e24d6c1d68300843f087c01d427da5be1f8c13e86ad0da2347a1a5c06b199a33041108ccb09ae1a0c2c191e72631087e24582808127047c0e2840b043e0ec4049821f00de047c06e81c5023e01bc10f80930696102c15982d121ca0e9c8cb8203003613ac34686c90f0e126c00992ad02ba06841b29205071a05749569197002e0acc965860b09d6004c0a7877b15262ab415485e50ab2120c66a434b8126087c037811f07920376059815d24da12dc9559289069606b406e916308b90f2620581c500de087c04994390d9a33dc65384d9029e2d3c0098d0b01664ab40ae959f02fe47841e4848b07ca460c2c8852522b50f9690295388793182c484888d1126424c41081c101da13eca2e4093843e047c0e2840b01260ec60098d07093e0ffa0fbc77b284230f2049c21f00de047c0e280070026024c67895192a55024e22f83b10d1a133c1fb849b03ee2ca45938c8d012631ea0fbc0132a3207dc68443b1a8721b340a7860b191e4be4156877b0fd21f9461e8fa3111a50821c6d51919e1087e0e2806f023e001c1c6845f0026087c1d884512a320ffa1d8c3c900260acc1d88477287e196c168868d19da0e44725849b0b460f946578b31165a024c65b43e5a7063da436288a909d216cc3bd8cf0843f0ec410f8477287e0f943bd85b31f4622449a594be87cb330465786551935087e6648cb51a2e087c44590b087930ec40be80a1034e27c40c18ccb196e0604652438d838a047c1c6865b06670acc275833287630ec467a8cc9028232d21d8c5ab079233021c6c06f023e0714003817d1a660e3405083b10f0e27fca8c85091a190ec63c389ff0d9a346467b87771a410df6928915f07622ec2107c14516bd01be037811f01120636003811f038a014c185406f823e381408f81c5000e102c0c6806f00a6004c3668c87093e323a0c6c053190501be00381c5023e0f9422f845308160df40c6805318fa3214646806f041e4e24a8c8c8e831b00ec63e8c7b191a083c0c643e580a6322a1c6c03b06150e1e01d956686fb004c0298403190d09f66538fb11a39087e68b8fb11945083e52f81470292320a0edc15d278e020c25b820e838b047c1f282b3038a4abc1f241c5838a076ca8c84da838b001c10f81db07ca4b2c70280310026124c13e9519049e) (ReplayFast.packedGroup 6 0x3f241e5827d10f60b5418483050836087c9cb86c72afe1d1c35784eb082e131423846af8c3a0fac53443b7a25e51ca1c6c5f3053e0e9a17dc38d0d5d010607984e900820edc18382fa8e9b1f64434474b856e4a6c54947498db20a3a13dc169004e0b04a4988730fc2485c13d931a8e8f1dd43bd85d6877f0efc040443b802a10ec913465189be11540368651109d1d0604083d88e7f02042d942e5a5961342128c5790b3a55fc1058251115222cc7b487ed00f24d1c00182e509a11c6e155871a8e6f4c1c262957a8e6b1a34abd42f389720bca37dc0fb03fe0ad49e482ec8b7b0e842de45dd88a64002187c67509aa11242ee8528826702cc0af92ed24e20e8409994090df608147f78423061d1116059822302ba11121c0c44f0701101e346844d080e05f469989f48e6311b45af472b8302058a18cc68d21ce0c6406d41638286552445581628e5304fc2494725819648149fa472389b204742c5471fa20a120a345d2cb074d048e34581228e374b2c9f24719a5960e7a386c023243d1c2e7f980768e0f4fdcabf4705a43e1172380c6e72afd1bde54094790b6d1bd636784f085b705742a281b38166567c16d835f03651bce0a5835886bb1fc47ca41338166057c1d0927116360d8c1ae81328ddb029c7d683e88dd7050c0a6862a871b06041c646e782be49c415880b325ba397c1d2815f074213142cb82cf0266502414b83631d3d0e8e15883a28dcb487c26c46e39dce4afa36fcf6f257d09260a182488dbb05fc1c881f088f70abc0ff90a908f6008236bd2e72afd03f613b82af03fe51ac07e86b7a772438418746b582061fc460b46ad810216ba239c33f08e518fe22986b706361fe435a45178c72220c1548fae803f1b6400f44c38d5a190213dc0ed04f511ce36b85170c7e4d82179c35b098504461798110883b456420e416582be0592069c0d308e50646271819084970aa4125443fa2b210fa00fc2dd003d1b6e10192008823165c9bd43f5829e10421b3c35b06cd03669fb80d881f3138c07c43f381020fca1a9c15507e907ee1a981fa8daf017483346d5858a0ab43d246b788a6139403686830d6d1b4636786cb02411b3694992208d931b3c2f946bf8d9e0f6235bd3e111051ad61d981ef27c907560bf8e7103a91abe0ea85c08d5b014c2d746ab813a0eb2352c2ad00f10e360c4849a86af163c1ab40fd83fe0abc870838d059e0b3407e438d83fe0abc1c6441382fe0604738862a800f001c209420b800e082a06ac00701a91a8600394288a63001c2984325800e0c9234fc00721ad1a6e003944a8d2f001c9924695800e317a349c00716811a460038b448cff001c5d5467b800e315233cc00716cd19de0038b648ceb001c6c14665800e2da232dc00718ad19660038c508cab001c620464f800e3a02326c00718c919260038c5c8c8f001c5c74645800e2f22320c007191118b60038d4a8c57001c69b4629800e3612313c00718d118960038c608c43001c62c4613800e2f2a308c0071721182e00386de8c13001c3094495800e1252302c0071da517f60038ee48be7001c77045ed800e2ffa2f2c00717f517860038c008bb7001c62945d7800e3d022e9c0071e7917460038d808b8b001c7a245c1800e39fa2d9c0071a2116be0038cfc8b5b001c61445a3800e30b22c5c0071e2115660038f168aa7001c78c454f800e3c722a5c0071ce5151e0038dd48a87001c615453d800e30ba294c0071e8514760038d128a23001c79f4509800e3d1a27dc0071dc513c60038e6489df001c74144db800e39f226cc0071c65135e0038d9a89ab001c72344d1800e3852253c0071751126e0038e448927001c721448d800e3922241c0071c7511de0038e2288bb001c7964451800e3caa21ec0071a0910de0038eae885b001c6bc442b800e3ca220cc0071db50ffe0038c4287db001c79743e9800e343a1f2c0071a290f6e0038cc687b3001c67243c9800e3a921ddc0071d710ece0038e928763001c75e43ad800e39621d3c0071d6d0e7e0038d56873b001c75d4387800e2fa21b4c0071add0d2e0038d608677001c5b54327800e37aa189c0071b510bfe0038de884eb001c6f34261800e2e32127c007171507de0038ddc83b3001c65041c5800e34a20dec0071bd906960038dc282b709dc13a411f800e020473240e5a47600fc3a9826480cb14ec0d093e28027060490e40078db6001c032801325a2076419d4013802632a4032c6db00ca001c07292d129a503960ec806582b6004c08f81a500ca154c76e4065800e09fc0388081014a01940098ed11cc62fe420584d9037a4cd43f18f6d0952541c1309431005e305c0478e2102fe03920dec00704fe51ac02e41a5823e004c36b92cb0d9a3cea08fc11f034a001c0ad801305fe014c12786cd064e1b5c18981bd1e72177492e8e40837b4afc3f2888d0fd23e8c3f18f691eda0aac029824f0076004c26c800709e206f40a681c51ebe07dc1ed8e3c837b0a1479881bd1dbd0c9e00986d71d690bfe009806507b10696205815b05fe093c00984d900e2019436686d7034a133c75a92bf0fc63db47b48313089a3cd47af8e408627004c79d41a580263cec0d2800684bb08842c1861082b709741f4815b145a001a0adc00700261b3436b815a80eb0c1c7be820300e90c2e04c905d057a2b3a12ec30b04b9))))) (q (q (q (ReplayFast.packedGroup 6 0x190433c833b1846187a091c10d04d63f2c1ee923a81df0434914923b0ea61d44a8e4095813e04cc04a81db211e4564077822109b614bc2bf848f22b214bc30982dd0816164427581230ca208cc4348f9f075903be0778175066503be8ac908f01de10ac241814305ba102c0b9957f0ef64b2c21b86390496140c17981b98196481439293af156105ce8ac908f0856050c0c080310b2213ac15f808b09720fb43069549115222cc7b68f69104202349f393830382070c16280ab072203b421486c50d86031c2008653096903be013908f05ba102c2c884eb0b9a137c247812301de05ccabf81b924fa441456c862f0c721fd4129881f1dea083411983b0837313ac2e6908f01de05ccabf848f02460b74205859102fe0604a36823309a2466c2fd81b90bbd08ce15e88f104f21c24119873285e7006c8cb4173891e137c013803102ea0afc04584b92af61f6c43490bf1f3e524c05591b309a103be24784df004e124c0c08c4524fa3c143f887f30c6a03bc435817283b74564956817f016605740ed82d50a5d076e8ac8595249e4ab40d0817f0166057484782dd081613ac0ed82d507fe0bccabf814f0ef60fb43c3860d08662ab454d891b155e27ea16ac031091e0ee488241dba2b24ab40bf908f085649f431c868a812b04cc04f908f22b228b41ed83e9087a076c26f803916be0254454954907c902560c08f6d1ed202549c182c507220acc87241db85ba102c191908f03b64ab40d080b302ba13ac2b082d505e655fc0a783e50c1a1dcc38742f3857e413c0458bf105e50c8e95685e7045d076e16a83e88267076c099809f0c5a133c8ac842d089a0e8c31542e38a4a4fcc14cc7870e65076e099809f0c5a104c30a859d004e17348ac842d0e6e123c2ef927d220a21a407786350fe605ce2328fbd0aad04ce316809f05ba102c099817322b2114c320842d081e133c31584a9050a137c01c8fcb0d6a005c34082d11efa0dbc14c417389d6162430a851f02e6190408684a9050a15d42b68fcb0ea61d3c29d912f17e207ea099c13301661644320833b099e0434254828503230fec292874f05c60322099d25d0c81027e04f835f026601240c8832303b6069c17d957f25960acca8c8671075a14bc31c82a9091e2b0c3318abc8647012406e81da8323012497381db02ea00c416e9481057e102c2e086130116138c0c884b309721fcc2d08879064614ba099c35f013e012409981db0692037417d9519004e0124228826709be49f456c862f0c72094ca4a83ba87130e441598cec869300c4abf907b0fe2424c43587f30fbe0d249c593692a32105a1a4c2dd0816084c0ae80b3093e4e2c85f848f085504ce02481330712076e053834903b60bea1c4c17500920b74a4082bf0816188404584b30972168422882672af621a47cf8389077504ce024818902660d260538fad03b6069c3af413382ea0b741a49481057e102c04584b309724c7c2d092e720f61fd445c818909c604cc20bd07b0fe621e40c484e3004e00c422986590856124c24792f5063a49f480092fb0a5a08e417c435f8c5a027c3b085d106be18aca8c842d0747123c38c435fa0f61fc443582dd08160cec21a840f0a3e05842c78aab083a4a241af80ff085a199c2478f9f073d0d8e5cb82d1060e0e8c3cf418b88a645e2099c5790c0213f2073c15f24e2131498b9289035a4acc1b180e706da14cc865411195862b1406dc727216e192a068c10d02be0db4099409f83161c04068809f07b616cc37680a707b2062403181db2afe069c5af8175028627c204fc09f0e92047a04fc76505f6027c24d84fb0ba6058c2e2409f8eca027cabf832501b6018c9c58a4508ed036e192957f082e17ca04fc765022218040ba81a705f60434254861d013e2dcc253847705722b0414f80db09a1044633d81a705f618741f582b902220e345604765821a02cc0ae91fd0c3a0fac1c592e72afe0354225874715e5034651683db0b660fa40c4860101ba069c5af80d10ec755fc0ba861d013d03460a18579271622a47b482b301a1037637380dc8ebf18741f58a0e8e03062c320840f0e021c4e1a586d90c511c062e8862d06aa424c22984e30af201b442984350dd63fd21aac18909c61fc445b91050efa0d5421644358c5a424c9c5870084bf181c21a8ac68317097c071cfad02ee1c4c05384a902ee484400d810d2a42147c066947f26624abc0c58be7154e395c96885eb01c615c212fc51f0ebe0bec32085d10c5a18ac12f87618e920d2a12fc25f0ec21c6662287f110d61c6212fc25f0ec34b44216425f8916043462287f5050a207c31492a327224f3c09e825f2afd1d7e10983570c8119f62c48f6d22fe19f20c6c7730a9d046e0c6811a8eb74b2ca9d46b38fc605fc359473789d6123c39b4759aafe053c20b4757a2b21dcc686432386460c7238ccf9f0e31177e275848f08721cdc3ed44fd89fa177a3aad09316111b1e06a8a068cfb13ac30a867d11be501c7a9467d89d6162430a9307091619f216ac4a905a90c2e168919485ab026418582d48d5f13ec36c85c48cfb3db4882817f212213ac2c486150bea11c42f887950d121aec29a87090e9e19f22ddc4b9096e12cc30a84718072137c2dd441b885e1dec1e84417854610bc182d57f0f0e112c3a3906a80f701ec55d42d585ba102c14284a9227e) (ReplayFast.packedGroup 6 0x120a095d57f16be4f9421e81490496140c06693eb0ade15d4295848b181a4d3a08dc08109d60ecc20c81e10cd63e7a082c0bd02122e4c0b48619283e13ac346811b204642cc87484b720c60b6416b8e4b0bde17d4333853b275a15240e8826d299d02f605e86050db2153a05ec0bd021205a45c980810c3213ac201817b0572022c25b90630326025c6b48027006213ac24793070fb621a498d8465217e094c28180150162033499d8208812f10641d981e1012d040604085f307d20e9c60a842a817b04240b48b930c324f0407d910d096e418c0c9826c813f01f403a8081000e1644275836906960cec33c86410146100c2168c15073e23c40428331099e101414c8708810b1644084816b06da529c38484cf062d01d603e8e0500fa0b7420580070c32507c084836925960e7c03a957f010a103c267820b0496140c049c4eb08ae3e9c11786530bd2159c3a7856e810b18640848bb10a3e457ca7193eb25fe50dc578862880eb4b2c1cf833b06d201f416e840b000e16442758109020a05ac1b684c32196100c216957b091e5352003c07d00ea02140038094806700c48748391151203e40558149065255fa003c1690212027c04980bd02020204084812b0d5e55fc0bd800703a60054055803302922a1a019c4d1182a4a3c2414007aafe1dec1d98477000e05241258503018e1e1c00d80b100662a0a080d57f02d20204095877b0d1a0adc85981ff25360b1416b82d9236a1be433385030202065424d863b09f5065601886a10ef6138c7c487f1212616d45848149091904063bd83d90c762d7a05ec109172605a45d8861b0a3e133435e95210672452499588f108c5024e04f80bd02122e4c0408101025606540ed84fb0c420eec8ba848b04ce0dac9478f5708760b6404941db832a00c415c868d02d2138c0e9801b0156024c14b82c507223e2454487f108ee1344414886b22ea0a7c12c830c83a7031c0628503063e074c0ed863911060a7c12c8b0483b713449a487f10eaa0ec20e9c3b308ee1d344414195810205ee1ec81338db20f92095c7490be50406346809f017a02040848b3f26c2531419490e9058a18bc281801501560e4409586a1026600c413d8211091e21a47b681011f1104ce2d98b5f031e47fa095c5d309262a241f44101a51e0c0a05ec17b0d79027e973810928ba14540b480b323fa51145c98081013e06549f591f7069e0d441a691e10e1208140108b6d008d027e08481691726020485981ff212a408c16b8021096e0d4c8c293a90e861cf40e98047093a15ca042c76100eb01f403a8e0506d101d603e8e0500fa174404280752afe44fc261809f0416103c965839f05521dec11485050a0e19dc33282dd0d525464216848f16862f0434386850bfe219446c860a813f4b2c3514075810a18ac2e8807d02d601d4261818f0b06217c3f8880705a204aca8c82d5085901d6220833b05ba102c04e807503e502162e8833b00fa0214261837d081e027cabf877b004e0b7420592cb073e18e4154849f085a123ca598f9f0d0221a47b691ed0202217a04fc33b1f4102160aa8109013a0b9c0ef913b18e501ee225834500f501f6042807d0a960da43028095211e15643ac8095211e1564302854b25ce13640c081630a9d02563a48604810b01f42a58369010a423c2ac92cb012a13641c480eb22b2162a04ac3c9211e1564275854b02ba4ab42ca924f25ce55fc22682a9029e1dec25c854f0f0e02f42198a9b15262ab4178891b0d8902162a5855309c628b42d7803120f61fc484980dd09b24da42ac8601271609248d994692afe03b4055850327a101f604f80950266076c03e8049014e423c16f948d010901fe03f84f085bf01f402480a7211e057405992ad02fe0b54973826b0f0e112c8ac852f085643e41f6426ba2b210620edc07d0092029c22994872afe423c8ac8397064a09ac15181da84d709ac278427f84ae0bf2135c477083217cc26f803901d6095e9db86b4822b55fc19281db054601fe20c81230be501f603f807d022a08ce27886d909dd04568478115010b0c9404281db81aa0c12042d57f010a0a8c1d94115a2b2423c08a84830856106439583ec822b04540918175027200e426f8181188a46cc0b187f1076220a44358639053e0dfa09cc6d90919048e23b8121188a4a04aa441158486175a03ec11500fa0f6a08ad15900fa029c376843d16be03ac1c8895080fb423c0868c2304fe51c488680172afe0c9406a878708961d1c1828a9b053601f42e7407fa2b20574956927103460684091807f07b6184c29783ad06f648a426f8639005a140ca37840d022901fe0ae92ad02fe456403f80a70dda10f4041910505721fd4abf83e5103e083203fc5950166057409c908f021a47f406292e7088a55fc22682df23ee1d1c17780d5153601fc56f814f0719048e95681a1034605749388a3703b60f6c3098c23095201fc09141db82ba49c40ed80a72045076e51b92ad0342068c2ca80b302ba04e4847810d08d2308c25494d9088a55fc03f812305be1d1c33d80d5029e2a6a099c133004e025404f845300da18b433286770696456421684df091e076c315818124ee49f456c87f10fe618d4318825710d621e4232831d25ea13d42c282f910a5076e8ac842d098e02cc209816105a904ce04a813282e7409422d4133814a)) (q (ReplayFast.packedGroup 6 0x5e422586c680af11b406380cb0936123423b855100ae097a073d519007902de01e849d000e01c401e80b7099e13a4599836b01ce165429c90b523061e4c35d80430bf2068c074813183521932074c59101660fec1b292370369039e003803d025602dc073957f01d204c43a484f0826300ac34d86a50fc63db4357907b02f503a62748b3305ba102c20e40e7807a13a4599800702562a5c0af80e702620f6c2e084e3083a13c415287a50baa0b140bf80e88263001c038803d016e133c27480e707e22a5c0998007007a04ac05b807101424a3c7ab86af07d618740218189141e06b42118130826713a4599841c816f12740b0858f251249c4738851f09d22ccc1b580b7096248dc2dc9437070647e2095d2d10079048e05184888237051c01c821d0006079a082c14b2a1d040601585890c2a040498387e310d24b7c99a8b61027a0a6c02e9493012d0406015848f03c20f6c9be921f0fc644c45af40ffa79e046a07dd04d01fe2aaa077c14b2091030e15285d481531b9c2414093839e4a8a042c14d078101f63a98661295900f60038071012600f40848081014601f4275941f0c32122404286ad0c0a162c2ac84d90062008c15284df028e48743d2817f058a07ac0b5828a810b001c0388093007a0204051807d0c32158424484cf010a55fc02e80a902020b0c38b40a991e21e1c39981c70acd021600380710102028c30c810902d607ac0bf8085012e2d843f18f6d220a35a204bc1e1012d02160b588f11742021203ec093012a001c0388093007a0204051816d051e01f4abf805d0db2090ca2384fa80fb001c049803d00fa0a3c04080c30db2025e47083b280fb05ac0038109065203eca628ba10036140c03e829b054a4f242f082ec80fb5244374403d8126001c038807d007a152c302858b054a1c8c22684cf0b7649743f190d50b5d00f603e8093000e01c40528097099e02a401e82c31d1e11341e2407f88960354510403d889a13ac01e807f16c235a43f18735026500f603880a5021a0bbc8818273050e005401e844d00fe0a946b482eb058a2cf41ad8367225e032429281fa815301c405480a50896035420340a981520a941cd8d688153164414484f10bc217cc20c81050245025e03e8093000e01c405285890c2a02a4077851f0c2a162427581790b8604ac04b8b610fc616ec6b4412b8a3e303cac382ef095211e4a3f85ea815313ac30a858920c2164447880a901df13ac02e93350fc61a342388d69083102a60bc85cb03561dfa03ec093000e025403880a501de01f41f5861d025602a406181908153043417784a9113e02a4528866f0cd2298c53284610a922962095c749083101f6077807d00e20294095818c832323841d983ad086e091c1dd418d818623843a483b2825700ac881925d002a00bc9e7809e81df01c4052820707e603bc1d78335017a0fac30e8a3911c6030c5338a510abe15a4336867326a102f628f80bc81df1d2402e931d09e23b7c27d40c38e92078205ec59d040e0ebc19a80c302f2069c17d80cb1416280c27f871d141a078c1954093800e01c416e840b259602f408480530792162c95f87e30fd23db47d1910502fe538c267855901de507c30c818d09b215fc0a39099012503be0bf869709b208ac8c28fe1097a2e5a05ed2cb05ba102c00380bd0a9614f41e4858b05564afc01c87230fd61f8c3f480b310c63db440f9223220a154c0bf867d0b2a156498b854f07ea55fa05ed2cb000e01c401d848b017a03bc095957f055a4cd43f187e70fbe06440ca825309d60b7420586150a3e158433e843d086e00c410b80ed2a3e15d20c8c007007601c4965848b017a03bc09580a105ba102c13e8191032b133c22681d2832316442c486150a3e064407f810f17e20c249ab93ed11bd064627585750ada1d4c3a7853b21962fc48b88dbe8257001c01d80712596122c05e80ef05ba102c0c8828304e204ac26781d30b2a057c98b83f7251206843448f531eb61bbc7e7412b8b2213ac2c486150a3e05e42e59061181e1dfc32986c3084a04aa0c8c007007601c4965848b017a03bc2c882dd081609f40c884cf03a616540af83fb251206543a79461246d074e01581d3087a10dc297842b090600c41558639029a1d5c0c0857f243a201425686a683a7123c1ed871b023a2d7a0cac59102be0db41fd419184fa164427586150a3e05e42e58c0f2a4a1dfc3a986530d861094169812b97e248dc3a240ef8b220b74205810d050a4a8c13e80ef0236133c095819102f904ae8fe80c527d6547208dc10d0c2a147c707847881df0a14a37803d04fa043410f80ef05762fc2077d46f007a00fc13e810d25460d9c064852503f656dca8e40bd800e00ec96580ef04ce02f4018848f086e14bc1558ede81df01f4003803b091600ac96582dd08160434142946f254609f400b802f007a13b4abf809f24ba1a6c90e817f0c3a2a74077410585c60fea05ec3db087a1c6c32f409f80e20bec34f921c80fb137c18140758fe220a4435830c800f01f40038075013e1a3405e81052afe423c0b48081283e046c356860509b20f242ac814904b21dec302957f0f0e153c4ff8a8b0862121c8508a9a823704245c984032afe423c0b480810c32507c080811b025606540a481d1086e45d4125848b0a0652d20e8cc150db20ec20cac4d1182a) (q (ReplayFast.packedGroup 6 0x207c097862702560b74205841d07d904ae01c803d00e2001c020812b1e1a55fc075814d0b3a0ab43bd93d306b21fac3f3817f10c61f7c0f883912a1e0f441f281bb036e008c540804f0a464c2a095c0411e1a55fc01e80eb029a1674038929902560ab49e987eb0fd2218c40f83ed025f543c36e820c8257001c25280411e1a55fc01e80eb029a167403882ad0ef64f4c1ac87eb0fd205fc4318fa303e20e441e881bb0ded03ae01e804105ba102c786957f01d6041433d83e9055a419c3f587e310c63db405c817f220a04aa05cd57f055a01c405c412b883a10aa082c311000d03ae01e800700823c34abf814b00e24a6402a842b055a01dc1ac87eb02fe218c05cc1f10bae0e44082403d800e010416e840b007a184c049c0af0c5900f6003869d007a02e42ce86eb01d655fc0be877b0126046e05087028127001c2528523021a08f47e18093018d03ae01e80b9000e0104075842d01ef13b49bc40eb8c5603ac15886d2807b010401e8007099613ac097403d807a02e400380410676028429180f72afe1dec0a780b30b3a18a43c3860d086629a44ff8a4d04464d5c60540f78166148c2ca82dd081615540af9317083e481482880cb03422fc491b83d707be08fc180403d81721674003804100924a642528523016604342e48ba31f860324828957f0cca19dc216831f0e5e073c09e877b09be00e4314838b086600f40bf8187030a50441c88371079e29dc565886106ee3db407b8f890b4e1fea079c4a507ee11ac18b92848173001c16e840b008202e4061c04109d6159400340bd8c2a0f3205cc40f0cf602ba020c007017202f406182210082051c8a184da8083030c17d80b9017a170427180f3008241241ed40418442138c5e381e502360ba4abf852f054a010427840f381860bec05e85c10172001c26d805501e5030e05c80bd0b82001c29180b301f6136c06183db025604f434d9051019655fc0768335075a4afc15587e3231e3db4245885f09764632095c0b9017a001c29180fb09b6030c1ed80230b8201cc3f48fa30255030e059810d20a204f406140bd800e02e403880bd026a02842d98023026e069c17d849b243e114480b875e826f02f409a85b30cb6188405c80070a4602cc07d85d3029a46843f58863026e05fc0a9957f0ef60ab4ab0863d0c8618bca968a8102ab0e440dd83d082a702cc038815f27e6502406583bb07be0aac1184137817202f409a85b3000e148c07d85d323421fa47d187e31eda429c25595130b8904d605e80b9000e148c03880551f86174c317814d01860bec24d81d708a2474c77f80a504a609dc09a83ba8187148c7e1862f00aa1724abf83eb150102f605c8071000e062406180a10266069c09b80f3027a04fc34f8731092641ec80b87f1017a1f9495f84d081e7138c05b80f2826f0624271844716be0ba4152871b07b104ce29180b301f604cc09e869b029a032cabf83e9066a41ec36f83a6826702cc0c484e30a4603cc22385790c020774abf815f27e641449f280ed05561c2a079d04907d1030e05c8071000e015409980c30dd61ca2061c00700aa01240c4845f026e180493480f302a61f8c40d88a9021607040e1869900020dcc3bc80c282a73db4a79871e826f062424985831f62015c3f1842b25fa4afc77f85f304ee0e9a099c007236212dc2918fc3094a043405c80710166172409b80c9027a073c7e58069002e00bc05292230fe21f947cb807682573c1c27740f3800e1294934850308d612cc94e80f28173001c34e80b881d3132c1ba80a71f1902e605b862d0ba2103c0c480b9034e03a4050875e81d318b420780b90dd618ac02486010af20624271800708be3ec41c2904506aa22a40e1880728d21a641b9938d0e2a0024061c153117902e633c833b0c5a001c29180b30172190483d8ef10fe214ac8498411271655fc1d2815f27e64144065839f01da0cdc0128eed0e12122c31e846e8173001c2e4957f2716424c1aa40b7a286001a02bd1050fe2201c90f813f27b500f62609104800f00f48ac80c300ae042401e800700e2154c05b80490062008c07384d90172181405190d50d6607a2073c1e5043a473cabf85590fe2529c3f292bf079102e60618553000e01c401e8057016e008c27185430b4616b408481b1017215642bc80e7200e03a429b848b025655fc3ad815100f2463c0e6924c825714f47d040e9a00e05542a1853d069e110c1e381ed079205fc40b40e78ab217ec0ee81132afd02e602b8155018600f429e810909d22ec430d851f22be02e413194e324a2303c0cb8ecf08fe0c2a05bc0b70d59030e01e915901ce1abc00380c301ce015c0248071014605b401e80e9025600c401584e909c6087423b82a50f4a12747ab8657030504ae2e985f3035e124a074c04900e2028c0f4817f01d2175435740e9854a0aac02e828d0765039e003805300ad030e02b803d000e01c405b87410e7e020405184e302da2d841f487e31eda53cc5af81e902fe0f0c04740b7a232130a02bc03d22b2001c02b80b70a96154c0c484e320920e3c0a5813f0ab255fc9fb84d8816f04ac2d78057807a127401e915900ae02dc095800700e202840d382fb0ebd015e05b812b007a001c14082fb01ce015c1ed85c1018613c202bc03d05020bec0d3851f0256001c03880a1251e464400a804300ae) (ReplayFast.packedGroup 6 0x2d405880cd219e30841978116826f04ac1ec807108be130a095c2dd0d7e047601b81370a22047401b812b00e214a422484e30272193c0ea830f20924fdc0a5957e827301c40b68053014504de095811d006e008c01885290892138c030864f00a604d63a485fc825f008c5f087e70fbe1f8c7b684df0872075c28594f88257047401b8023006204ac097821d0a5104be01b91430a2104ae26a812b0a4656a407d85108257008c01895a90a521384327411d806e147206ad19301aa1f8a08dc57b0afa220208bc6db06c9041e821957081ab221c7b684e501a9041634182ad1f1d03de5b0854a81e71ce439d847d0ca903ae04981ef0c09035630085790312128435c875c819f0ac42519551019e0b3c36040cf85621b6c14283b7022e1d4c5528264818755fc3bd859d00e2012408d40bf8d96175a05cc6cb07c902de22e85290c920672049c0070891023637886ff0756163203ec0810a3901de0a88a1e80cf1a947d280de8083020404e807d02d6121201bc037000e010402cc5230c320424995948509460c54ac7856d0a76148c08494850c324cac2c884eb253e558425b914703261e542794057810201641374041816e015c0388041006e001c03b820b00ce024c2e986a12afe07742fd81090a4655840468315206d024e033807700ae55fc02080b703ca01feabf82ad00e2124c42e825080fb04242918081013a12948758fc3233a073c0644077816e015c0208037000e02fc1de801b00ee01fc03e85d30d42051c046c015041e16cc01181090a46128c43385c509fe1dcc2b685fb237501fe15282ab1efa0eca03ec077031e138c0038037077a005405885230212521405b805709464a7cab08867096612e427f85710e7a01f414782e9048501de0038037077a005410780b50036148c084816b019a0db405f948500ae010424d867f09a22d7c27190cb05561e9416280ce80cf2e740034057800e1a743898007067a00dc02b861909d6128c0834057800e128c01b83bf0082450c5d1918d081e18ac2e886410c5212cc25c93490ee61fc484990a506c6082a020c0372b52001a01ec18100ad00de01b803d046500de020807700ce010401b803d000e11dc20c90170be6000c0904041806e023401e806700820a9408e8138808311dc38683d8806f00dc020803d04d601de36c804122b20fb201bc0410b2a02340338071007a029400384df00ee184c5e384f107b60a9486a87a50fc60b147b691050b3205fc01b807e80ef019c03b814d0b3a01042ca8071007a029404982a527a60d643f1817f1eda3dd416285bd2afe0354225878721ed024e0338077029a167426f80410b2a0234038803d014a0f648d090490fc605fc7b68f7502420b143b985bd01aa31d203bc09309be01042ca808d00ce001c152868d17d60fa486a87a50fd61f8c16288631eda01dc8824093807a010408285f280ff16f4161807e80ef05fc2de80b880cf01040038077000e019c251809280cf030c01e8067069618ac0c081630c51030e0208007075200f404680a70082001c1a58641173a0e7c14f825920de55fc161842f02cd023600384a5011a024e5d18006811b001c01e85b080ef184c5e3809280cf010400380c3081e19ec2ed80ae807b023403b82210186136c01e814700ce04dc03880a125960ac427783ad19da1dcc155823107ce28ba033c08d00ee088400380c309b615fc01e81470c2601c496584ef075a1dcc01482ab237617ec033817d047a4fac1f7406785a21a3425282dd08160c1c7be82b10b5207d400b820308de045c3178f9100cd01de04682dd0816184c03b841d0a5d01de01e808d000e010403b83db004600c403880a10622136c2ca84df1e1a55fc0a882ad0ef61a9409787a502361fac3f3817f058a512443187df0a4602cc1c883d307a20c7c21480c901da0134129830880ef0234003804105ba102c01e831109b6165430984eb253203cc29784b91e1a55fc0a882ad00ee1f8c7b68f75058a1b1436184710f2a178c32985be811b00f40388007008203ac07b957f0d3e02342ce817d025604d409bc0710b3a05f434f80a10a8255fa09ad29909060ab40c0901501560434828412b807a010407580f72afe01c434f808d055a4f4c09a8160811b001c15680770fc63db47b4812b026e054c0c0817b2092023425582c5024e0e440c1909d26f1060e2758565085505ee1f49017087904de7b682dd0816311433f867d092504ae94c80550856311424940f7808200f4075812b000e04dc0b0817b030203dc241417b825605ec001800701ee0fb20bdc14d16be468482487e909563e8ca89848c82c3001c0eb8b5f23421fac3f490431f4612343b99513095e55b415582e4826f010401e80eb02564a6409b848307da000e2bf814d0c1a1dcca8991bb1152000c7b493b2826f00f402080eb0256075c09a92bf05c904d60eb814d000e1fac3f490431f4612343b99513252e12bc2818fc30c5e1a9c1558b9d09a104ae09b8007026a04ac097816101ee10aa0b0c6150b1205e47dd41538926405c2414137800e0b7420584eb02fe060433f8493099218542c4851b19f217c43c085352b8904d609e813f09261324929412f89be0d64824871a8257001c94c8055085619ec249921f00520c641d340eb80823c34abf803d01d605342ce8071055a4f4c3f587e910c6)))) (q (q (ReplayFast.packedGroup 6 0x137446787e3020a01e4abf80d10109017e1d38437075a15e422a80390c1e488a01fc03d00be0e1c00282dd08160eec01783a7253210dc01f83ad03ae1344032959f120e043401b809e80bf00bc002805f0ba644fc0179299085619ec014810d006e001416e840b09b6487c249959f050a027e25480e50df9017e002803f00be1154966808e80bf0014966805f011f1b2c1f6406981a255fa02fc02900da017cabf80d1010a0aac03c87e309ba1b2c2bf848c80bf00e4272804929be1f8c43a80f329be00e403680290fc608943f590430fda041418d81130c6e18cc08d887d092a1ac201fd13f000900f6002913f007a00bc002803f092619ec02ec2dd08160abc0ff86b6807f00f400282dd08160abc0ff803f0c261adc110403f800a5074317827728d655fc1568c71020900f6002941d055e09dc854872f03fe046401782dd0816438401f8591007a03f4867805f013a1b6c0b982cf06f20d9201ec00504ee3bfc33d83ff0afe00f489f8612807f001413b946b2afe00bc01f867b0c4202c4313403f823201c4002827728d6082cabf82af05ba102c07e809d02fa069c17d82ad14f500be272800505ba102c038810d24ba002c01f82770b021a7c02e802b25be1f8c7b6803b091648ac951802f29b2023c04f8f8902fe18542c882c5299a017e867916680bb1604abf800504ee3bfc005925d00aa162c26c854b188a1fc43f29318807f0014966803f000a002c92e805509ca0174014805f0a9614bc009803a80bf015492e803f00ba00a4272800500be00ec245801309060a140c0813f01e9004e2458005001649740868039050a4e4495181790025017e02a925d007e017401486e50b15017600286ab079210dcad384d0807f04341e58004802703fc04f400b813a056c92b40078056004a002c081000a017c0158071014a1bd48e980070d9e102c2f08419243e197c23b84fb22060bbc032959f007e43fa003c02b054a106490f82ab00ba11dc1da83b2800b017c22f8007009201f402f845f000e001415285fc800b01c402f845f000e00141f9839c800b017c31c810d00be117c003806901464cd43748f630fd61f8c281800b105a001418f80c901661352051c05f08be001c327406984a6043402f8071266a1f9c43681c909160294034405f816a01c404080a500be18142a591d3058e162c0518f7480bf017c357808100e20294252810d0a4612148d8859100d24674ac08fc3019212dc25c866f039e0f841fc85750ae21d0c2f1876f228d02d601b805f00e214a404080a508924a643279543021a129402a852308ba005403485111f8603240eb81cf0b92135202fc5cd003e017a051c7f10fca028c09f814d09b249742ac40a380e212441f983c880bf01c404080a509c6047c30281890182550c24283b3005e04f402f407f804600c43ee87f125d1000603880cb00fe039c05192570002036407d93490fe21f9408b81272afe01c407380a300fe02d40d38179228611b407b84f0822f01c407380a301f6000406c93490fe21f9403f80cb016a008c1d9816d0542069c1d6957f02f211b2073c0fb000203649a487f5103e01fc06580b5023a045c073957f0d460eb41f183b081cf0e1c16e840b26921fd445c802300620ec457183ad0212006c02980e6822f03ec00080d9022e4d22093c2a7028a311a06cc07f019603ec05a800109a2036440b4117822e1fc203fc0cb01f602d40008023006204740938493088e088403f84d9165e014c23b407f8926111c110867f094e008c0188b2f00fe006c23b4127800203ec065802326924dcc3f883a7022f1f9451340cb81f602d40008023023a139403880cb173a045c9a4818f26e61fc4824855910d6082c09f936109b618bc9f894c4822f2e7408b40cb9d9a03ec000811d0d52147c08b93490fe21f9440380cb07224c64abf8335056a51ac0bc83fd048242aa08bc0b50002008c018811d09ca1364597847700a6161c04f40cb831e160c5448127015604f40a280cb066a55fa07dc11d0d96171206cc17f29c60bea05ac001023a139405a865b0c4203ecabf815f25ba0e84262940901b205fc14d86e1214d03ee05a80fb0ba60004011811d09ca1aa40388151209201cc0bf87e31eda40f40f782c509f6045c1dd9167055e4d6c26287a3230a0ab40508408822f008c0a880730fd6410c08b95690209045e011815100e61fac8218553022718e408240b5816a03ee1be80ef8a3e03ea05ac11d016a03bcad4855900a61b22077c0b50cf6176c00080230062047427284db20f606243f887f30fca1f7c077957f074a419c14d8113074e05949f9945b0b2e14940768709009a08041a14113853a1b9c2f940b58002008c22380b52afe054403987e91f461cb42778001023a13940a8802300e61f8c3f48fa30e5a15e4ad4854f08a6134a05ac0b50da2047205ac001023a1aa403880b50f1e17fc08980a10c3a0e943cd8a6a816b111c27786271f4102c639685ff0d9900062d980b107b60004abf80b50b5e17641f240018b6602c41ed818900e2028409583d90dce2d7c0d38731027e3ec40bc87e307d2464c24c80010fe2488a05ac0b107b616cc09980b107b655fc0a585b3031204742728b5f0b060e141f183e4816304ac1ec86930d2216cc09b85af2b522d7c00d81e52afd006e2918109077a0ac40b5836d0036) (q (ReplayFast.packedGroup 6 0xc7cf402b8552545a00ec037003638142fe401b806e1b3c324840305ba020401b8007003610f401c851d00da507c5af857f046e0d7200dc01b003a123ca0f84830afe13da00ec01b09ca07bc3f8886b004e114c57e8a3b08ce094c3179495283e1a0c08184d080371174a0f848f003645d41ce401b89aa05a413d957f054605243bd82b703fe425454984b92271001e00380370002007434e867500361b3c1a5401ba83e00c434e80010cf2067421680370cea115434184e50c56040c3f884a306763e2485382c502fe006a00ec00700ae00dc28e80010c8242e435f4007800e1ab489f85ae800f001c00083690c3212cc25b8037003a17d48a5802b02ae4a2c286402b8b161154049800106d21a0c27284d902061fc4075809b218d007600385430c32418c0cf819b09b200742c58539093a01ba00ec57f012600041b4806d046e1fc470280ea800f00dc00084490d9e0da46798604800b139c2e3400388060782000c03d228600fc002800307b2102c01e800100e216bc261802b00760f6c2458035087a487c5af86e71ce255fc0bf82ad0de5000e0028001007a185428f80030d0600fc2728023000e007430280450fc63db4853817f009a39c426c81810a96042430b915f29c615d4839832d11e501363f287e3000a00040018683004600742d185ad0c2a147c2c484e5091612742c5833f260e01fc15584b3250e1c8a022d067144e0ab41e485872afd007630a851f0b12132447d8fbb19f218bc09e81790ee201ccabf81070fd5001e001803f081600f400280070916127401d88e10bc217942f68473012d001e0018005000200f430a851f007e102c00e8035000e55ac24785e50bda025c4708472800f000c018803f007a139420c80530a5e0114824800702fe39c424140458a5e052c09f80a92afd00d630a851f003a1624201914b0502068c01a403f8d9e000a01ec03d0da2000a01ec003017e00f400280b90005006ea0f81090c321644291855d231a006c2ba846f11e61c849f58e4b26c643ba01ec2dd007a102c029800500021864001802300da0424a0f803f0a46067499580450fc601042bf84dd011d011616e840b00e201cc00d820a807f0014000941f0006008c03684d90afe2f843f184dd0806162a01ec2dd0816000c341802309ca00f408580850fc63db481e82c5007e0ac402091410c063f7c1c886130a96554414a40418d96123201fc08500e205f4061403d800a01c405080230062000c272800120de55fc34d877b055a1a9482487a50fd61f9c0bf82c50592218c3ef94111c620e441e884290612094c02681b70c8a034a01ac539241254e491b94e4805f0a943bd80770b6a141423085070d4e1b643438685002722143044003800a00dc28e869518b6004c049800308ba00bc26f848f0c9e01fc3f2805321aa17f2001c005000200dc00185110c2a147c31286490a7216e41cc8427093a482491b856c805f06c40028001006e000c28886150a3e004c049851d0046117490f84d5250e12ccab581008007004c0498037000a147462d86950002173401792f9029a1f8c3f38f6d10ea1f7c001845d09be123c88292f5087253e49c98035063a23941a080f1047248c2001c005000200dc28e80310026024c017814d00e206c405092f90fce1f7c24e928d002a00f43f48fa3103e1fac4319043000655fc156803f09aa16541fa8508807f0ab43bd814d0afe001c2da84ad08c21a9a001c037000a00bc000849d0c920114001403d8362008c01d88e5009e17f428180ed2b2e03241ce83350a0100be0098093006e001428e8c5b0c921a54000864f283e1354097840308b9004e0028001006e164428e802318b6189432486950b9a01b429180130c9e02dc84b941f0c32042422a84df0a2213542bf8be1028e41243f187e502fe3db4427807f1eea1a0424582c5231a11bc2ba856d11e61d4c3a7853b0c7a451c7e6879709f1004e01b80050a3a008c00984d5005e144480b8704805f00dc009800389aa000c2844013806e148c0028649000202f4288814d0026117429c84e7092e0114240846f2afe1dec15686610c5e30f42fd856a802700dc002851d000202f428891a10fd6218c0a685950166137c824817f02764c5c1c8957f002617f4152841a8027137c01b800500021644312851d20de55fc009839d0daa1572009c005000200dc837957f0296137c2c8851d0c4a19241538c470fc63db481e90a7058a05fc0468090800b001401b802f0c4a043401e845d0026112402a8523008214447e1864f029a075c31784d50166034402e80c92afe4fac54085fb07dd004e01b802f007a1174312800505ba102c0158013073a017407e84d5013a487c3274013805600dc017803d08ba00e426f8005040e44fc01d864f0026487c01f851109aa1fac0a6806101a2218c90e85292afe05fc155863928222a043bd8154807f00ac01b802f007a117490f919309aa4974288403da59a0012017c005259a00fc01e802f000a017c03283a7079200ac06a913f07590196017805f007e0014014809f007201942ac913f09b6487c76f8493054e01a2032c09f0052017c01f800501aa44fc03286390a95027e014802f007e001421580d5227e14ba02fc03f007a00bc29180411f8618bc02f808f00cb00fc017803900ca1b8c26d4065805200fc03685790556) (ReplayFast.packedGroup 6 0x16ac059813d0006139403682bd257241742fb84b707b6152c955803108a605fc85387f10fe61fe443588530fbe062c2d290bf0b820844245862f00ad001600b80050d9613ba006c45305c200aa002c00d002e1a0c00480390022007424d877b075e000c2ce926d0566132c26c800509a20aa431c8a9301b62a42002c003056649b425c86db010612dc2c8867f00920b7420581ff0a8a00cc0b9802d1c960014241401d801a004400b800309ca02cc06e906d02fe429c3fa881f041a189c001805f002d004600b868300721dec001859d002210842d9869101660ebc16e840b05664784010838100d24f92008c0170012000c5168b5e801b05741d7800305ba102c00b859d001a004433f82b311fe1a0c3bd8087007212e424d86db007e07fc8b38173003900fe26c83af09a20aa431c8a2f01b628aa00ec2b3010e12e425b84b311fe136433f82dd0816254494d80fd1c962d7c2fa85f9000a1534241848f14a900460048016801b05740018017013200745af800980120034008402d8062005c27282c505ea3e248ae87f10c5e21ac892804d09b100760ae801700620104008c4e500220022001c02d002e139400e92e70b2611dc302868308a6040c00487f109e21d04001934909f50076abf801d0bc2102c00b80370d061dec01f84770166057402184f1014e00e4086837b09f6414428181b30c0a145c2a283b28087057405980170d06178420584e500da507c04081090e8256a427d916b23fa00c430285790a061454867818b0c7e1fe48c590ac807f005c3418149007e1d0400180310a4e13ea01fc0170d0613c40538039001213ec22a92990831007600b84e500da1a0c01f815d02d211dc278801d001315fc34184e50d6a0c6c004880f276500fea46957f0ef6240481186050766114c29885170056140c467884f0afe169423b80b3037100e69c584a1115100b63678016803b0034008c0112365005e01b802d0a52005c26a80010cea00e4327801d01ba17f201cc037000219d40168e05026900b601b8017008e135200ec037002e1354000867500c61b5a00bc037003a193c01684e30a52137c22e92990b22005c3128649000219d4019839127063da4454805c80670adc87489512156433c0538339007d00b601b801d0c9e06040a18017000219d4016851d006246cc17e801104ad00b601b80010cea46bc01b8449005a14a494c845d0072007432780170002013c33a402d806e00743278143002e000433a802d0a3a29147b585032716016cabf402d806e00743278143002e000433a803124ea03e43f88391212600b432e938b2afd00b601b8001122619d200ec017006e000433a8003021205a4568852900fa167c0194017806e000433a8051006e005c294818f09c6000433a839d003a381401b80010cea05a408485fd00fa0a7c8ba90a704b201d200ec037073a18e422f80170a52063c08c80010cea167432781a70c021d8c0d380370c9e14a41ce80010cea16741d780630ef60aa42fe82b30221005e01b839d0c920074327801b008e13540c0802d05360a7c15485fd2afe520404c837502ea1474224808b0c7212e493e845d251a127400a80170086460c827829318420932016c01b005a014634e8092805b00dc00e864f028616441ce86250c92006c31c802d0a061494441824b219e21a4abf8f69057205d49c18a91072247042cd402d806e0e7431c801d0c9e06042bf81430232006c3128649005a0ae40ba808314f64094030882b10da492c7cf8051091611743c992992a72005c61080a680c300dc00e864f115a0176aa48508805b00dc00e864f008e1354abf877b005a234c3f98809005612b47af402daafe00dc023801d0c9e006c2ce802d0a3a4a645168114805b21b47cf848b10561dec01b801d0c9e011c26a8181005a18e400d85cd24fa117429c87932412005400b805d101a202c82187f5005612b493a405d830200dc312864918b64e349c1800f015a0e441c982190436096412a825b063e17f41a380c905662afc08789f70521011e01b801d0c9e006c973957f0ef6053c023839d00c20174281824b0946024a02ec037073a02cc0ae9177037218e42244047803600dc312864900de00860ff82b727724ab402e802100ca0684166826908f6011a037c01b006e189432482da80c300dc00e864f00364b9cabf814f073a55fc3bd8ba301660574224824b0c72140c0dc405f80360acc030957f0d9e102c0a7877b09ca16542ce92ad249e02cc0ae928900ca06841d58083058a0b3417b845900be48dc90287f10a06113c8498a9b14ea06fc2db406985522a4a032c2b30b2a164492780b302ba4a241d5926d00ca12e48fe86db246d0196867853f0e110186973801a80bf49ec95640578c262f1c247852f0f2610fc00b8043034609b4367822d057a13c2027c4530286060413f404d804e0112012c3ad0a5e152c0128045891e119a01fc2f5210d00f62a5822108a6040a00dc001006e006a01ac0b302be413c2ad401d806e0004001801b8cea001e36586288007006c7028003283e11da001c01b1c0a001c04083d900da0074341845309ca15fc43f886d020621dc00180270816186408484030832078497a846508ce14ac281862f0ada15bc33994948007007400d8e050d06001c04084e50816114c03683b3283e11dc2bf887f10da))) (q (ReplayFast.packedGroup 6 0x14003859d0f0e06c400580a7089643e2004d2cb00350016abf814f0c1a1dcc0168005002a468401191bb055a019c3f587e90aee0094431881f01660fd2002d57f0866053c30681b10ee616740028025016605745568a9b0c3a1654111924f26ae0dc40624005829e004406f88b110c64b2c159868d05a20a5400d839105520f42000c03d002a00240148053000255fc01b803d002a002400582cb000a008ca9e8025028e01cc3f3886d0026005c0988402802700a41658005004645148e88503298a006a004c03d002a00dc000957f2a7a009416580050262067400b800900b20082004c023028e01cc3f1857f00d61372000c03d002a00dc0a882cb000a008c00c8001036217343bd86a50fd61f9c3f4904310da3e8ca0f80250afe019c2da8041072a002401480530a0e1414005802f03921b64318801280132e7401b803d283e00940208391002a0544165800500461a943f48fa30ef615fc2da85030fd620b415683af001200460088020808300540a882cb000a008c35287e91f461dec2bf85b50a0604243f18f690fd6218c15683d302520c7c05580c880131a3400d81090596001401e80150046010400582c304b2002414b4041807a00540298059005100fe36c800c807b04c40158011004200f40578028807b00dc01e957f0ef60044010868d0c320b2c0028e0500160a8c8ac8017091e507c0848169004a15fc0a4803f0a06031c06680ab063e01047cf874b00350106438886910c63da41ea8245024900fe01388af228900f6008802102de467c00581f900520b2c00281310056456437d81d1002d00e62bf8005002a008c2894037800600cc00a82cb212e00a402981228067423c0014031800e0282016c0070009000600086468057000430840298002151a012c00109ad00860008326803f0004189401d80020bfa00dc0011b610066000824e802f00040fb401580020712006c0010379002e00081a4801307d410a9362800f000400381a50db206f2003c001000e36c40048277055e0b3c85584152a35002600080071b62184413081ff055e438489786fc800f001c0008a2d038a1fac95f4007905a001c0868001145a00340e2854700760024155800b027a0c8495e400b800228b400684cf038a151c31c802905561a3c03c85030fc641347b484d700320bfc004820701fe005437e4007800220b48218a2d038a00342a3803b0c72002401482ab000e06c400b859d029a1a3c03c87e91f460434190800b02fa55fc9c5810505fe1134193400b800228b40e2800d0a8e0aac003814d0d1e043401480790fd23e8c28194650015005e0008a2d038a001c13a8017027e052c38384d68033000451681c50036001a00bc001145a0714155802900f21f8c7b4800d0a8e09d44168639000e005c17f801909ae006e92080ab001e0d8200cc001145a071400685470d1e140c00381b106ad005e000801108ea0c9a008c0010d9606f2006c001001a015413a400d8002002451681c500520aac003814d00f21fac3f490431f460034abf877b037a146487a8503095e54bc237400d8002184413080cf000228b40e282ab0052001c0a680790fd23e8c786800b89ae55240de4009800228b40e2848b007612942a34007800244fc189400580020762001c2750003000c00d908f000200dc29486cf000e001400084fa800f006c9b48002800b000c847801a800700dc0018511000602fa000c0010b9a007a000c0030002001c002840f22860da2002c007006e000433a8453000a00c434190010012001c2e680030002103c077862a8013001c00180010012103c1be862a800f00dc00180070a2217cc341800b092649bc2ac800d28ba140c00887112702175c1d3957f0eea145a008c0030016124c2e680dc801b000c00584930b9a042406e400b8006002c34e8558801700dc001851100131a0c05d8004800f001401880370a3e188c9b480170bfa004423b4005800a000c00380090a4646241f48177001500260028007000600241f48a2d0be50026003800509c6173401b806d02ee3eb400e82130016026408f85fd08ee1814341858308a6214c45b80088017133493683d8800f00142718037000600040368675081e19041a5868324ba002c02a862b0c5a0da42c1845310a622dc00340058006000416e8005001a103c02a8640801b148c00184cb231249cc1f486ed0d2600640e586bc800b001416e80370006000433a840f0c820da492e80810c5600343164005806e0014367851c800b0b742e6800301020254002818903aa136a002c02124ba0012010c02100564f0c012402b806e000c288800d092500962e682dd0102069c01b80032afe0a8c367851109aa3eb40a0807a8043114c16e8081006e000c26d864f2786519c12e40058006001200ed06901120f6200bc0030c0a49942f940118d061772006c583044d00265718120800f2b8c3144005806e1b3c28840038002000c00380168007000c70280052afe0034973801700120102006c0052afe05d400182bf011612e4a40856300060014abf948101320f6c01883750a96114c00b868302ea0afc04584b909ca01b41d6863925ce088401e857f20021fc442785c11f1221a416284bf0049001600b84e500da0ebc002814f0b561a0c00883ad001a08ec2a5400d8ef6145c2d2800c8023005c002814f0d06) (q (ReplayFast.packedGroup 4 0x44016956b22b2005a004c011000a000c004801501c6002400a8005000605c4266909500120054002800300164994014400b80120054002800300364abc0168e050016305400b868d057245543514009801200fc00540098012003400e80050006003c8a18028801f0aac016802300a618e401d8013003e0094303850f25c2003c0258f62802704c4015802d2ad6107400b4005801a0014003c6d90015001600380051c0a007a003c013004a001400f8001003a17fc00387730071004e002801f000200742ff8579005a004c0ab8159002a55fc01180768027001400f80132b5200a2009c005003e000400e802d002621bc4398fa30fda2c24281810928ba005486a80530015004e002801f0026006c008802d11e2009c002801f0b3a04c4015810905c645ac2908503032e06648a283c7002d004e4418503016604240634005800a004c9738007002206c4009800501d200a400c801b0c7200b401381750c1a167401281432a9222b44368045002e456400e861d034e55e200cc02d000e06c4009800501d200a40138175002204c4015865d0582521c25b80a700320094aa488ad10da524c247827901ae005a00cc335262e4a240708269046a07f401a4013800a18340088773005a00540a686d9004646ec005857f1e1a0092002c59d0f0e) (ReplayFast.packedGroup 1 0xc0048001000a00cc0184003801a00140018fad002a003c014800b000d003e0048011000a04b4001400b8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37690 : (runProg 6 (evenMask 217) (s37690,get4 s37690 0) p37690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h54 h56 h66 h71 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),(R Z4769 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,(R Z6464 u104 104),Z1550,Z1550⟩,⟨Z2439,Z7298,Z2439,Z2439⟩⟩,⟨⟨Z293,Z3663,Z293,Z293⟩,⟨Z1032,Z5066,Z1032,Z1032⟩,⟨Z1812,Z6719,Z1812,Z1812⟩,⟨Z2700,(R Z7466 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,⟨Z1248,Z5760,Z1248,Z1248⟩,⟨Z2112,Z6846,Z2112,Z2112⟩,⟨(R u121 Z2940 121),(R Z7706 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z726,Z4360,Z726,Z726⟩,⟨(R u91 Z1423 91),(R Z6106 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2290 37),(R Z7011 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3203⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3475,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z914,(R Z4802 u8 8),Z914,Z914⟩,⟨(R u91 Z1592 91),(R Z6530 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),Z7334,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3719,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1109,Z5159,Z1109,Z1109⟩,⟨(R u116 Z1854 116),(R (R Z6740 u71 71) u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u56 (R u54 Z2766 54) 56),Z7516,(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z625,(R Z4012 u8 8),Z625,Z625⟩,⟨Z1325,Z5852,Z1325,Z1325⟩,⟨(R u108 Z2157 108),(R Z6883 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2974 121),(R Z7758 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z763,Z4472,Z763,Z763⟩,⟨(R u85 Z1481 85),Z6238,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2333,(R Z7068 u71 71),Z2333,Z2333⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),(R Z4842 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1646,(R Z6571 u104 104),Z1646,Z1646⟩,⟨Z2577,(R Z7369 u128 128),Z2577,Z2577⟩⟩,⟨⟨(R u74 Z501 74),Z3763,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1138,Z5215,Z1138,Z1138⟩,⟨(R u101 Z1898 101),Z6782,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2854 u120 120),Z7555,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z674,Z4148,Z674,Z674⟩,⟨(R u27 Z1365 27),(R Z5998 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2214,Z6932,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7807 u104 104) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4580,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1509,Z6310,Z1509,Z1509⟩,⟨Z2376,(R Z7108 u71 71),Z2376,Z2376⟩,Z3280⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3598,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1012 u52 52),(R Z4882 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1726,(R Z6624 u104 104),Z1726,Z1726⟩,⟨(R u116 Z2675 116),Z7424,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3837,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1203,Z5472,Z1203,Z1203⟩,⟨(R u37 Z1972 37),Z6819,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2914 57),(R Z7661 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4256,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1391 91),Z6054,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2265 108),(R Z6974 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z820,Z4688,Z820,Z820⟩,⟨Z1532,Z6366,Z1532,Z1532⟩,⟨Z2408,(R Z7140 u71 71),Z2408,Z2408⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z884,(R Z4774 u8 8),Z884,Z884⟩,⟨(R u27 Z1559 27),Z6486,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,Z7305,Z2449,Z2449⟩⟩,⟨⟨(R Z297 u69 69),Z3670,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1036,Z5081,Z1036,Z1036⟩,⟨Z1817,(R Z6723 u104 104),Z1817,Z1817⟩,⟨(R u101 Z2738 101),Z7481,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3882,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R Z1252 u120 120),Z5777,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2138 u44 44),Z6851,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2945 121),Z7721,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z733,Z4400,Z733,Z733⟩,⟨(R u91 Z1427 91),(R Z6122 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2304 101),Z7025,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,(R Z4806 u8 8),Z927,Z927⟩,⟨Z1606,(R Z6537 u104 104),Z1606,Z1606⟩,⟨(R u121 Z2516 121),Z7343,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z405 u104 104),Z3742,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u54 Z1113 54),Z5172,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6747 u71 71) u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2806,Z7526,Z2806,Z2806⟩⟩,⟨⟨Z643,(R Z4028 u8 8),Z643,Z643⟩,⟨(R Z1331 u10 10),Z5955,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u74 Z2162 74),(R (R Z6893 u71 71) u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2978 121),(R Z7770 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z773,Z4508,Z773,Z773⟩,⟨Z1489,(R Z6262 u104 104),Z1489,Z1489⟩,⟨Z2342,(R (R Z7074 u71 71) u104 104),Z2342,Z2342⟩,Z3267⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨(R u91 Z977 91),(R Z4852 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1655 u128 128),Z6595,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2587,(R (R Z7376 u104 104) u128 128),Z2587,Z2587⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3789,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1167,Z5276,Z1167,Z1167⟩,⟨(R u101 Z1936 101),Z6787,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2858,(R Z7566 u128 128),Z2858,Z2858⟩⟩,⟨⟨Z681,Z4164,Z681,Z681⟩,⟨(R u91 Z1378 91),Z6010,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2252 108),Z6937,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3074 u52 52),Z7835,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z806,Z4612,Z806,Z806⟩,⟨Z1515,(R Z6319 u104 104),Z1515,Z1515⟩,⟨Z2380,(R (R Z7117 u71 71) u128 128),Z2380,Z2380⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3632,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1016,(R Z4887 u8 8),Z1016,Z1016⟩,⟨(R Z1737 u38 38),(R (R Z6628 u104 104) u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2682 116),Z7434,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3854,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1214 56),Z5507,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z1996 101),Z6824,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2924 57),Z7673,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4280,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1395 27),(R Z6071 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),Z6986,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z824,Z4708,Z824,Z824⟩,⟨Z1537,(R Z6372 u104 104),Z1537,Z1537⟩,⟨Z2420,(R (R Z7147 u71 71) u104 104),Z2420,Z2420⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,(R Z4781 u8 8),Z898,Z898⟩,⟨(R u27 Z1570 27),(R Z6492 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2458 u44 44),Z7310,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R Z323 u8 8),Z3692,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5096,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1825,(R Z6730 u128 128),Z1825,Z1825⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7502,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z608,(R Z3980 u8 8),Z608,Z608⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5796,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2144 108),(R Z6858 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2950 57),(R Z7733 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z742,Z4428,Z742,Z742⟩,⟨Z1447,(R (R Z6140 u71 71) u104 104),Z1447,Z1447⟩,⟨(R u101 Z2313 101),(R Z7036 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3233⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z934 u66 66),(R Z4812 u8 8),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1621,Z6548,Z1621,Z1621⟩,⟨(R u54 Z2547 54),(R Z7352 u128 128),(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3747,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1123 85),Z5181,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6770,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2811 56),Z7533,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z660,(R Z4048 u8 8),Z660,Z660⟩,⟨(R u74 Z1347 74),Z5967,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2194 u44 44),Z6917,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2982 121),Z7782,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z777,Z4524,Z777,Z777⟩,⟨Z1501,Z6274,Z1501,Z1501⟩,⟨(R Z2351 u38 38),(R Z7084 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3577,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z985,(R Z4861 u8 8),Z985,Z985⟩,⟨Z1659,(R Z6605 u104 104),Z1659,Z1659⟩,⟨(R Z2619 u52 52),Z7390,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u27 Z515 27),Z3811,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1178 85),Z5388,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1958,Z6795,Z1958,Z1958⟩,⟨(R u56 Z2867 56),Z7643,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z691,Z4196,Z691,Z691⟩,⟨(R u91 Z1382 91),(R Z6025 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2256 108),Z6944,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z811,Z4644,Z811,Z811⟩,⟨Z1524,Z6342,Z1524,Z1524⟩,⟨Z2386,(R Z7126 u71 71),Z2386,Z2386⟩,Z3327⟩⟩,⟨⟨⟨Z247,Z3639,Z247,Z247⟩,⟨(R u116 Z1022 116),(R Z4901 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1763 u66 66),Z6682,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u116 Z2689 116),(R Z7443 u128 128),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z582,Z3861,Z582,Z582⟩,⟨Z1229,Z5735,Z1229,Z1229⟩,⟨(R u56 Z2028 56),Z6830,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2931 121),(R Z7681 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z712,Z4308,Z712,Z712⟩,⟨(R u27 Z1399 27),Z6093,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),Z6995,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3158⟩,⟨⟨Z828,(R Z4751 u8 8),Z828,Z828⟩,⟨Z1541,(R Z6399 u128 128),Z1541,Z1541⟩,⟨Z2430,(R (R Z7162 u71 71) u128 128),Z2430,Z2430⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R Z4789 u8 8),Z906,Z906⟩,⟨(R u91 Z1585 91),(R Z6503 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2468 108),Z7315,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z391,Z3713,Z391,Z391⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5136,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 Z1847 116),(R Z6736 u71 71),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u54 Z2758 54),(R Z7511 u128 128),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z618,(R Z3992 u8 8),Z618,Z618⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5814,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2152 74),Z6872,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2954 57),(R Z7743 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z753,Z4448,Z753,Z753⟩,⟨Z1470,(R (R Z6168 u71 71) u128 128),Z1470,Z1470⟩,⟨(R u101 Z2322 101),(R Z7059 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3538,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z945 27),(R Z4831 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1635,(R Z6567 u128 128),Z1635,Z1635⟩,⟨(R u54 Z2560 54),(R Z7361 u128 128),(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3754,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1129 85),Z5192,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1892 101),Z6777,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2821,(R Z7541 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R Z669 u69 69),Z4116,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u74 Z1353 74),Z5982,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2201 108),Z6926,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7790 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z784,Z4544,Z784,Z784⟩,⟨Z1505,(R Z6290 u128 128),Z1505,Z1505⟩,⟨Z2367,(R Z7089 u71 71),Z2367,Z2367⟩,Z3276⟩⟩,⟨⟨⟨Z176,Z3591,Z176,Z176⟩,⟨Z1001,(R Z4869 u8 8),Z1001,Z1001⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6612 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2627 116),(R Z7403 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3828,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1189 85),Z5441,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1962 37),Z6800,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u54 Z2874 54) 56),(R Z7651 u128 128),(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z700,Z4228,Z700,Z700⟩,⟨(R u91 Z1387 91),Z6040,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2260 108),Z6953,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z815,Z4664,Z815,Z815⟩,⟨Z1528,Z6361,Z1528,Z1528⟩,⟨Z2395,(R Z7135 u71 71),Z2395,Z2395⟩,Z3341⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3645,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u116 Z1028 116),Z5020,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1787,(R Z6712 u128 128),Z1787,Z1787⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7453 u104 104),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3866,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1238,Z5750,Z1238,Z1238⟩,⟨(R u57 Z2074 57),(R Z6838 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2935 121),Z7695,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4328,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1403 27),(R Z6097 u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),(R Z7001 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u54 Z3175 54)⟩,⟨⟨(R u1 Z840 1),(R Z4759 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1545,Z6460,Z1545,Z1545⟩,⟨Z2434,Z7293,Z2434,Z2434⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4771 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1552,Z6469,Z1552,Z1552⟩,⟨Z2443,(R Z7299 u104 104),Z2443,Z2443⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3665,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u116 Z1033 116),Z5071,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1813,Z6720,Z1813,Z1813⟩,⟨(R u54 (R u37 Z2703 37) 54),(R (R Z7467 u104 104) u128 128),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R u108 Z598 108),Z3876,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1249 u120 120),Z5767,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2117,(R Z6847 u128 128),Z2117,Z2117⟩,⟨(R u121 Z2941 121),(R Z7707 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z728,Z4364,Z728,Z728⟩,⟨(R u91 Z1424 91),(R Z6110 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),(R Z7014 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3479,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z918,(R Z4803 u8 8),Z918,Z918⟩,⟨(R u91 Z1596 91),(R Z6531 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2493 57),(R Z7335 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3721,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u54 Z1110 54),Z5160,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6742 u71 71),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u56 (R u54 Z2768 54) 56),(R Z7521 u128 128),(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨Z631,(R Z4016 u8 8),Z631,Z631⟩,⟨(R Z1328 u10 10),Z5872,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6886 u71 71),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2975 121),Z7761,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z766,Z4476,Z766,Z766⟩,⟨(R u85 Z1482 85),Z6250,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2335,(R Z7070 u71 71),Z2335,Z2335⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z970 91),(R Z4843 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,(R Z6572 u104 104),Z1649,Z1649⟩,⟨(R u116 Z2581 116),(R Z7371 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3784,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1147 u118 118),Z5216,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1899 101),Z6783,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2855 u120 120),(R Z7556 u128 128),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z675,Z4152,Z675,Z675⟩,⟨(R u27 Z1372 27),(R Z5999 u104 104),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2222,Z6934,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7810 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4584,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1510,Z6314,Z1510,Z1510⟩,⟨Z2377,(R (R Z7110 u71 71) u104 104),Z2377,Z2377⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3603,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1013 u52 52),(R Z4883 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1733 u38 38),(R (R Z6625 u104 104) u128 128),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2676 116),Z7425,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3839,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1205 56),Z5474,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1973 37),Z6820,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2915 57),(R Z7662 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z705,Z4264,Z705,Z705⟩,⟨(R u91 Z1392 91),Z6060,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2266 108),(R Z6981 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z821,Z4692,Z821,Z821⟩,⟨Z1533,(R Z6369 u104 104),Z1533,Z1533⟩,⟨Z2414,(R Z7143 u71 71),Z2414,Z2414⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z887,(R Z4775 u8 8),Z887,Z887⟩,⟨(R u27 Z1564 27),(R Z6489 u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,(R Z7306 u128 128),Z2450,Z2450⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3689,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1070 85),Z5086,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1818,Z6725,Z1818,Z1818⟩,⟨(R u101 Z2740 101),(R Z7482 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z605 74),Z3883,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1253 u120 120),Z5778,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6854,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2947 57),(R Z7722 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z735,Z4412,Z735,Z735⟩,⟨(R u91 Z1429 91),(R (R Z6137 u71 71) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2307 101),(R Z7026 u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z930 u66 66),(R Z4807 u8 8),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1609,(R Z6538 u104 104),Z1609,Z1609⟩,⟨(R u121 Z2529 121),(R Z7345 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z406,Z3743,Z406,Z406⟩,⟨(R u54 Z1114 54),Z5175,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u37 Z1879 37),Z6764,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2807 56),Z7529,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z644,(R Z4032 u8 8),Z644,Z644⟩,⟨(R Z1332 u10 10),Z5956,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨Z2170,(R Z6896 u71 71),Z2170,Z2170⟩,⟨(R u121 Z2979 121),(R Z7771 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4512,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u85 Z1493 85),(R Z6264 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2345,(R Z7080 u71 71),Z2345,Z2345⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨Z161,Z3572,Z161,Z161⟩,⟨(R u91 Z979 91),(R Z4856 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1656 u128 128),Z6596,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2592 u118 118),Z7383,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3791,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R Z1170 u21 21),Z5371,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1938 101),Z6788,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 (R u54 Z2861 54) 56),Z7633,(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨Z685,Z4180,Z685,Z685⟩,⟨(R u91 Z1379 91),Z6021,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),(R Z6938 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7836 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z808,Z4616,Z808,Z808⟩,⟨Z1519,(R Z6320 u104 104),Z1519,Z1519⟩,⟨Z2381,(R Z7118 u71 71),Z2381,Z2381⟩,Z3317⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3633,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1018,(R Z4888 u8 8),Z1018,Z1018⟩,⟨(R Z1760 u66 66),Z6654,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u116 Z2683 116),(R Z7436 u104 104),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z560,Z3858,Z560,Z560⟩,⟨(R u56 Z1219 56),Z5550,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z1998 101),Z6827,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2926 57),Z7676,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u74 Z709 74),Z4288,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1396 27),(R Z6072 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2270 108),Z6990,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z825,Z4724,Z825,Z825⟩,⟨Z1538,Z6378,Z1538,Z1538⟩,⟨Z2424,(R (R Z7150 u71 71) u104 104),Z2424,Z2424⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,(R Z4782 u8 8),Z901,Z901⟩,⟨(R u27 Z1571 27),Z6496,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2460 u44 44),Z7311,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R Z324 u8 8),Z3696,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5100,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1831,(R Z6732 u71 71),Z1831,Z1831⟩,⟨(R u56 (R u54 Z2754 54) 56),(R Z7504 u104 104),(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨(R u108 Z609 108),(R Z3983 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5799,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2145 108),(R Z6861 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2951 57),Z7735,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z744,Z4432,Z744,Z744⟩,⟨Z1450,(R Z6162 u71 71),Z1450,Z1450⟩,⟨(R u101 Z2316 101),(R Z7053 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3510,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z935 u66 66),(R Z4816 u8 8),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1622,Z6550,Z1622,Z1622⟩,⟨(R u54 Z2548 54),(R Z7354 u104 104),(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3749,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1124 85),Z5185,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1889 101),(R Z6771 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2813 56),Z7534,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z665 u69 69),Z4052,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u74 Z1349 74),Z5970,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2195 u44 44),Z6921,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2998,Z7785,Z2998,Z2998⟩⟩,⟨⟨Z778,Z4528,Z778,Z778⟩,⟨Z1502,Z6286,Z1502,Z1502⟩,⟨(R Z2353 u38 38),(R Z7085 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3578,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z989,(R Z4862 u8 8),Z989,Z989⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6606 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2621 116),(R Z7397 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3813,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1181,Z5401,Z1181,Z1181⟩,⟨(R u37 Z1959 37),Z6796,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2868 56),(R Z7644 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R Z694 u10 10),Z4212,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1383 91),(R Z6027 u128 128),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2257 108),(R Z6945 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z812,Z4648,Z812,Z812⟩,⟨Z1525,(R Z6348 u128 128),Z1525,Z1525⟩,⟨Z2388,(R (R Z7127 u71 71) u128 128),Z2388,Z2388⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3641,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1025 116),Z4906,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1765,(R Z6709 u128 128),Z1765,Z1765⟩,⟨(R u116 Z2693 116),(R Z7445 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3862,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1232,Z5736,Z1232,Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6831 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R Z7687 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z713,Z4312,Z713,Z713⟩,⟨(R u27 Z1400 27),Z6094,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),Z6996,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u54 Z3172 54)⟩,⟨⟨Z829,(R Z4753 u8 8),Z829,Z829⟩,⟨Z1542,(R Z6400 u128 128),Z1542,Z1542⟩,⟨Z2431,(R Z7165 u71 71),Z2431,Z2431⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R Z4792 u8 8),Z908,Z908⟩,⟨(R u91 Z1586 91),(R Z6504 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2474 108),Z7318,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z393,Z3715,Z393,Z393⟩,⟨Z1095,Z5146,Z1095,Z1095⟩,⟨Z1848,(R Z6737 u71 71),Z1848,Z1848⟩,⟨(R u54 Z2760 54),Z7512,(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨Z619,(R Z3996 u8 8),Z619,Z619⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5841,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2154 108),(R Z6873 u128 128),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2955 57),(R Z7746 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z754,Z4460,Z754,Z754⟩,⟨(R Z1473 u21 21),Z6233,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2325,(R (R Z7060 u71 71) u104 104),Z2325,Z2325⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3539,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z947 27),(R Z4836 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1640,(R Z6568 u128 128),Z1640,Z1640⟩,⟨Z2561,(R Z7362 u104 104),Z2561,Z2561⟩⟩,⟨⟨(R u74 Z486 74),Z3756,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1132,Z5211,Z1132,Z1132⟩,⟨(R u101 Z1894 101),(R Z6778 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2843,(R Z7544 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z670 u69 69),Z4120,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1355,Z5986,Z1355,Z1355⟩,⟨(R u108 Z2203 108),Z6927,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7796 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z787,Z4548,Z787,Z787⟩,⟨Z1506,(R Z6291 u128 128),Z1506,Z1506⟩,⟨Z2368,(R Z7090 u71 71),Z2368,Z2368⟩,Z3277⟩⟩,⟨⟨⟨Z184,Z3593,Z184,Z184⟩,⟨Z1003,(R Z4870 u8 8),Z1003,Z1003⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6621 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2630 116),Z7405,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1199 u71 71),Z5443,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1969 37),Z6801,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R u54 Z2875 54) 56),(R Z7652 u104 104),(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z701,Z4244,Z701,Z701⟩,⟨(R u91 Z1388 91),Z6042,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2261 108),Z6954,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z817,Z4668,Z817,Z817⟩,⟨Z1529,Z6362,Z1529,Z1529⟩,⟨Z2401,(R (R Z7136 u71 71) u128 128),Z2401,Z2401⟩,Z3351⟩⟩,⟨⟨⟨Z287,Z3652,Z287,Z287⟩,⟨Z1029,Z5058,Z1029,Z1029⟩,⟨Z1788,(R Z6713 u71 71),Z1788,Z1788⟩,⟨(R u116 Z2697 116),(R Z7460 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u74 Z592 74),Z3868,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1239,Z5751,Z1239,Z1239⟩,⟨(R u57 Z2076 57),Z6839,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2936 121),(R Z7696 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z717,Z4332,Z717,Z717⟩,⟨(R u27 Z1404 27),(R Z6098 u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2281 37),Z7007,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u54 Z3178 54)⟩,⟨⟨(R Z852 u21 21),(R Z4761 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1546,(R Z6461 u104 104),Z1546,Z1546⟩,⟨Z2435,Z7295,Z2435,Z2435⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4772 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1553,Z6471,Z1553,Z1553⟩,⟨Z2444,Z7301,Z2444,Z2444⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3666,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u116 Z1034 116),Z5072,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1814,Z6721,Z1814,Z1814⟩,⟨(R u54 (R u37 Z2706 37) 54),Z7474,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u74 Z602 74),Z3880,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1250 u120 120),Z5772,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2122,(R Z6848 u104 104),Z2122,Z2122⟩,⟨(R u121 Z2943 121),(R Z7710 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z729,Z4384,Z729,Z729⟩,⟨(R u91 Z1425 91),(R Z6113 u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2294 37),(R (R Z7015 u104 104) u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3483,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R Z4804 u8 8),Z920,Z920⟩,⟨(R u91 Z1597 91),(R Z6532 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2499 57),Z7341,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3722,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u54 Z1111 54),Z5165,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u108 Z1859 108),(R Z6743 u71 71),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u54 Z2771 54),(R Z7523 u104 104),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z640,(R Z4020 u8 8),Z640,Z640⟩,⟨Z1329,Z5895,Z1329,Z1329⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6887 u71 71),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2976 121),(R Z7762 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4488,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1483,Z6254,Z1483,Z1483⟩,⟨Z2336,(R Z7072 u71 71),Z2336,Z2336⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3568,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z971 91),(R Z4847 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z6578,Z1653,Z1653⟩,⟨(R u116 Z2582 116),(R Z7372 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3786,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1148,Z5220,Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z6784,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2856 u120 120),Z7559,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z679,Z4156,Z679,Z679⟩,⟨(R u27 Z1374 27),(R Z6000 u104 104),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2250 108),Z6935,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,(R (R Z7811 u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z803 u8 8),Z4588,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1511,(R Z6317 u104 104),Z1511,Z1511⟩,⟨Z2378,(R Z7112 u71 71),Z2378,Z2378⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3613,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1014 u52 52),(R Z4884 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1734 u38 38),(R (R Z6626 u104 104) u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2677 116),(R Z7426 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3840,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u56 Z1208 56),Z5479,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1974 37),(R Z6821 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2917 57),(R Z7665 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z706,Z4272,Z706,Z706⟩,⟨(R u91 Z1393 91),(R Z6069 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),Z6982,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z822,Z4700,Z822,Z822⟩,⟨Z1534,(R Z6370 u104 104),Z1534,Z1534⟩,⟨Z2415,(R (R Z7144 u71 71) u128 128),Z2415,Z2415⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3447,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,(R Z4776 u8 8),Z894,Z894⟩,⟨(R u27 Z1565 27),(R Z6490 u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,Z7308,Z2451,Z2451⟩⟩,⟨⟨(R Z321 u8 8),Z3690,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1073 85),Z5093,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1819,Z6726,Z1819,Z1819⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7488 u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3886,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1254,Z5782,Z1254,Z1254⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6855 u128 128),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2948 57),(R Z7726 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z738,Z4416,Z738,Z738⟩,⟨(R u91 Z1430 91),(R (R Z6138 u71 71) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2310 101),Z7029,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z932 u66 66),(R Z4810 u8 8),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1618,(R Z6539 u104 104),Z1618,Z1618⟩,⟨Z2537,Z7347,Z2537,Z2537⟩⟩,⟨⟨(R u1 Z417 1),Z3745,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u54 Z1115 54),Z5176,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u37 Z1880 37),Z6765,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2808 56),(R Z7530 u128 128),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z647,(R Z4040 u8 8),Z647,Z647⟩,⟨Z1344,Z5965,Z1344,Z1344⟩,⟨Z2181,(R Z6899 u71 71),Z2181,Z2181⟩,⟨(R u121 Z2980 121),(R Z7774 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4516,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1496,Z6270,Z1496,Z1496⟩,⟨Z2348,(R (R Z7081 u71 71) u128 128),Z2348,Z2348⟩,Z3270⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3574,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z980 91),(R Z4857 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1657 u128 128),(R Z6598 u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2594,Z7386,Z2594,Z2594⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3792,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u85 Z1175 85),Z5381,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1940 101),Z6791,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 (R u54 Z2862 54) 56),(R Z7635 u104 104),(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z686,Z4184,Z686,Z686⟩,⟨(R u91 Z1380 91),Z6023,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2254 108),Z6940,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7842 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z809,Z4620,Z809,Z809⟩,⟨Z1520,Z6328,Z1520,Z1520⟩,⟨Z2382,(R Z7119 u71 71),Z2382,Z2382⟩,Z3319⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3635,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1019 116),(R Z4891 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1761 u66 66),(R Z6670 u128 128),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u116 Z2687 116),Z7438,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z565,Z3859,Z565,Z565⟩,⟨(R Z1222 u8 8),Z5616,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6828 u128 128),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u57 Z2929 57),(R Z7677 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4292,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1397 27),Z6078,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),(R Z6991 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z826,Z4728,Z826,Z826⟩,⟨Z1539,Z6380,Z1539,Z1539⟩,⟨Z2427,(R (R (R Z7151 u71 71) u104 104) u128 128),Z2427,Z2427⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,(R Z4783 u8 8),Z904,Z904⟩,⟨(R u91 Z1580 91),(R Z6501 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2462 108),(R Z7312 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z326,Z3707,Z326,Z326⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5114,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6733 u71 71),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u56 (R u54 Z2755 54) 56),Z7506,(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨(R u108 Z610 108),(R Z3984 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5800,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6862 u104 104) u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2952 57),(R Z7740 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z747,Z4436,Z747,Z747⟩,⟨Z1457,(R Z6164 u71 71),Z1457,Z1457⟩,⟨(R u101 Z2317 101),(R Z7054 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3512,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z938 27),(R Z4826 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1626,(R Z6565 u128 128),Z1626,Z1626⟩,⟨(R u54 Z2558 54),Z7356,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3750,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1126 85),Z5186,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1890 101),Z6773,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2815 56),(R Z7538 u128 128),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z666 u69 69),Z4080,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u74 Z1350 74),Z5972,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2197 108),Z6922,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7786 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z781,Z4532,Z781,Z781⟩,⟨Z1503,Z6288,Z1503,Z1503⟩,⟨(R Z2354 u38 38),(R Z7086 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3274⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3579,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z992,(R Z4866 u8 8),Z992,Z992⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6608 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2623 116),Z7399,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3816,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1183,Z5431,Z1183,Z1183⟩,⟨(R u37 Z1960 37),Z6797,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2869 56),Z7646,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z698 74),Z4216,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1384 91),(R Z6028 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2258 108),Z6949,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3105⟩,⟨⟨Z813,Z4652,Z813,Z813⟩,⟨Z1526,Z6354,Z1526,Z1526⟩,⟨Z2389,(R (R Z7129 u71 71) u104 104),Z2389,Z2389⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3642,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1026,Z4919,Z1026,Z1026⟩,⟨Z1773,(R Z6710 u128 128),Z1773,Z1773⟩,⟨(R (R u116 Z2694 116) u120 120),Z7447,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3863,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1233,Z5737,Z1233,Z1233⟩,⟨(R u57 Z2067 57),Z6833,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),(R Z7689 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4320,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1401 27),Z6095,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z6999,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u54 Z3173 54)⟩,⟨⟨Z830,(R Z4757 u8 8),Z830,Z830⟩,⟨Z1543,Z6454,Z1543,Z1543⟩,⟨Z2432,(R (R Z7166 u71 71) u128 128),Z2432,Z2432⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z4797 u8 8),Z909,Z909⟩,⟨(R u91 Z1590 91),Z6510,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7319 u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z396,Z3716,Z396,Z396⟩,⟨Z1107,Z5151,Z1107,Z1107⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6738 u71 71),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u54 Z2762 54),Z7513,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z621,(R Z4000 u8 8),Z621,Z621⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5850,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2155 108),Z6876,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2956 57),(R (R Z7747 u104 104) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z757,Z4464,Z757,Z757⟩,⟨(R u85 Z1475 85),Z6234,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2329,(R Z7066 u71 71),Z2329,Z2329⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),(R Z4838 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,(R Z6569 u104 104),Z1643,Z1643⟩,⟨(R u116 Z2570 116),Z7365,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u74 Z488 74),Z3757,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1133,Z5212,Z1133,Z1133⟩,⟨(R u101 Z1895 101),Z6779,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2850,(R (R Z7545 u104 104) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,⟨(R u27 Z1363 27),Z5990,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2205 108),Z6930,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7803 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z790,Z4552,Z790,Z790⟩,⟨Z1507,Z6294,Z1507,Z1507⟩,⟨Z2371,(R Z7093 u71 71),Z2371,Z2371⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨Z185,Z3595,Z185,Z185⟩,⟨Z1006,(R Z4874 u8 8),Z1006,Z1006⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6622 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2639,Z7409,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z544 91),Z3833,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,Z5452,Z1201,Z1201⟩,⟨(R u37 Z1970 37),Z6804,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2879 56),Z7655,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 Z702 74),Z4248,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1389 91),Z6044,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2262 108),(R Z6958 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z818,Z4672,Z818,Z818⟩,⟨Z1530,Z6363,Z1530,Z1530⟩,⟨Z2404,(R (R Z7137 u71 71) u104 104),Z2404,Z2404⟩,Z3352⟩⟩,⟨⟨⟨Z288,Z3656,Z288,Z288⟩,⟨(R u116 Z1030 116),Z5062,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1791,Z6715,Z1791,Z1791⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7462 u104 104),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u74 Z593 74),Z3873,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1241,Z5752,Z1241,Z1241⟩,⟨(R u121 Z2093 121),(R Z6840 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2938 121),(R Z7697 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z721,Z4336,Z721,Z721⟩,⟨(R u91 Z1421 91),(R Z6099 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2284 37),(R Z7008 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3181⟩,⟨⟨(R u65 Z859 65),(R Z4762 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1547,(R Z6462 u104 104),Z1547,Z1547⟩,⟨Z2437,Z7296,Z2437,Z2437⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3443,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,(R Z4773 u8 8),Z883,Z883⟩,⟨(R u27 Z1554 27),Z6472,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2445,Z7302,Z2445,Z2445⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3668,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u116 Z1035 116),Z5079,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1815,Z6722,Z1815,Z1815⟩,⟨(R u54 (R u37 Z2708 37) 54),(R Z7478 u128 128),(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R u74 Z603 74),Z3881,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1251 u120 120),Z5773,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2134,Z6850,Z2134,Z2134⟩,⟨(R u121 Z2944 121),(R (R Z7711 u104 104) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z732,Z4388,Z732,Z732⟩,⟨(R u91 Z1426 91),(R Z6115 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2296 37),Z7022,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R Z4805 u8 8),Z924,Z924⟩,⟨(R u91 Z1598 91),Z6534,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2506 57),(R Z7342 u128 128),(R u57 Z2506 57),(R u57 Z2506 57)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3724,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1112,Z5171,Z1112,Z1112⟩,⟨(R u116 Z1860 116),(R Z6746 u71 71),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7525,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z642,(R Z4024 u8 8),Z642,Z642⟩,⟨(R Z1330 u10 10),Z5953,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2161 74),(R Z6892 u71 71),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2977 121),(R Z7768 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4504,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u85 Z1487 85),Z6258,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2341,(R Z7073 u71 71),Z2341,Z2341⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3569,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z973 91),(R Z4849 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1654 u128 128),Z6582,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2583 116),(R Z7375 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3787,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1158,Z5261,Z1158,Z1158⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6785 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2857 u120 120),(R Z7560 u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z680,Z4160,Z680,Z680⟩,⟨(R u27 Z1377 27),Z6006,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2251 108),Z6936,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7817 u104 104) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z805,Z4596,Z805,Z805⟩,⟨Z1513,(R Z6318 u104 104),Z1513,Z1513⟩,⟨Z2379,(R Z7116 u71 71),Z2379,Z2379⟩,Z3283⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3620,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1015 u52 52),(R Z4886 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1735 u38 38),(R (R Z6627 u104 104) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2681 116),(R Z7433 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3841,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1212,Z5492,Z1212,Z1212⟩,⟨(R u101 Z1995 101),Z6823,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2919 57),(R (R Z7666 u104 104) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z707,Z4276,Z707,Z707⟩,⟨Z1394,(R Z6070 u104 104),Z1394,Z1394⟩,⟨(R u108 Z2268 108),(R Z6984 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z823,Z4704,Z823,Z823⟩,⟨Z1536,(R Z6371 u104 104),Z1536,Z1536⟩,⟨Z2418,(R (R Z7146 u71 71) u104 104),Z2418,Z2418⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,(R Z4777 u8 8),Z896,Z896⟩,⟨(R u27 Z1566 27),(R Z6491 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,Z7309,Z2455,Z2455⟩⟩,⟨⟨(R Z322 u8 8),Z3691,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1077 85),Z5095,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1822,Z6729,Z1822,Z1822⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7501,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z3976 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5788,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6857 u104 104),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2949 57),(R Z7732 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z739,Z4424,Z739,Z739⟩,⟨Z1446,(R (R Z6139 u71 71) u104 104),Z1446,Z1446⟩,⟨(R u101 Z2311 101),(R Z7030 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3219⟩⟩,⟨⟨⟨Z88,Z3508,Z88,Z88⟩,⟨(R Z933 u66 66),(R Z4811 u8 8),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1620,(R Z6540 u104 104),Z1620,Z1620⟩,⟨Z2541,Z7351,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z424 1),Z3746,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1122 85),Z5177,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1885 37),Z6768,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2810 56),(R Z7531 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z654,(R Z4044 u8 8),Z654,Z654⟩,⟨(R u74 Z1345 74),Z5966,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2193 u44 44),(R (R Z6900 u71 71) u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),(R (R Z7775 u104 104) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4520,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1500,Z6272,Z1500,Z1500⟩,⟨(R Z2350 u38 38),(R Z7083 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3271⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3575,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z982 91),(R Z4859 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1658 u128 128),(R Z6600 u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2616 u52 52),(R Z7387 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,⟨(R u85 Z1176 85),Z5383,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z1957 u104 104) u118 118),(R Z6792 u128 128),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u56 (R u54 Z2863 54) 56),(R Z7642 u128 128),(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨Z687,Z4188,Z687,Z687⟩,⟨(R u91 Z1381 91),Z6024,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2255 108),Z6941,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7848 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z810,Z4624,Z810,Z810⟩,⟨Z1523,Z6330,Z1523,Z1523⟩,⟨Z2383,(R (R Z7120 u71 71) u104 104),Z2383,Z2383⟩,Z3322⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3637,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1021,(R Z4892 u8 8),Z1021,Z1021⟩,⟨(R Z1762 u66 66),(R Z6672 u128 128),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u116 Z2688 116),Z7442,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z570,Z3860,Z570,Z570⟩,⟨Z1228,Z5671,Z1228,Z1228⟩,⟨(R u56 Z2019 56),Z6829,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2930 121),Z7680,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z711,Z4304,Z711,Z711⟩,⟨(R u27 Z1398 27),Z6080,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),(R Z6993 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3155⟩,⟨⟨Z827,Z4732,Z827,Z827⟩,⟨Z1540,(R Z6397 u128 128),Z1540,Z1540⟩,⟨Z2429,(R Z7161 u71 71),Z2429,Z2429⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,(R Z4784 u8 8),Z905,Z905⟩,⟨(R u91 Z1584 91),(R Z6502 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2465,Z7314,Z2465,Z2465⟩⟩,⟨⟨Z390,Z3708,Z390,Z390⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5125,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z1846 108),(R Z6734 u71 71),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 (R u54 Z2757 54) 56),Z7507,(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨(R u108 Z611 108),(R Z3988 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5805,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2150 74),Z6869,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2953 57),(R Z7742 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z751,Z4444,Z751,Z751⟩,⟨(R Z1469 u21 21),(R (R Z6166 u71 71) u128 128),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2320 101),(R Z7058 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3253⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3514,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z941 27),(R Z4827 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1634,(R Z6566 u128 128),Z1634,Z1634⟩,⟨(R u54 Z2559 54),Z7360,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3752,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1127 85),Z5190,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1891 101),Z6774,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2819,(R Z7540 u104 104),Z2819,Z2819⟩⟩,⟨⟨(R Z668 u69 69),Z4112,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u74 Z1352 74),Z5976,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2198 108),(R Z6924 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7789,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z783,Z4536,Z783,Z783⟩,⟨Z1504,(R Z6289 u128 128),Z1504,Z1504⟩,⟨(R Z2355 u38 38),(R (R Z7087 u71 71) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨Z172,Z3589,Z172,Z172⟩,⟨Z995,(R Z4867 u8 8),Z995,Z995⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6610 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2626 116),Z7400,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3823,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1187 85),Z5432,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1961 37),(R Z6798 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7650,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z699,Z4224,Z699,Z699⟩,⟨(R u91 Z1385 91),Z6038,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2259 108),(R Z6951 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z814,Z4656,Z814,Z814⟩,⟨Z1527,Z6358,Z1527,Z1527⟩,⟨Z2392,(R Z7131 u71 71),Z2392,Z2392⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3644,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1027,Z5010,Z1027,Z1027⟩,⟨Z1786,(R Z6711 u128 128),Z1786,Z1786⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7452 u128 128),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3864,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1235,Z5741,Z1235,Z1235⟩,⟨(R u57 Z2070 57),Z6837,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2934 121),Z7691,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4324,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1402 27),Z6096,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,(R Z7000 u128 128),Z2276,Z2276⟩,Z3174⟩,⟨⟨(R u1 Z833 1),(R Z4758 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1544,Z6458,Z1544,Z1544⟩,⟨Z2433,(R (R Z7172 u71 71) u128 128),Z2433,Z2433⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,(R Z4801 u8 8),Z911,Z911⟩,⟨(R u91 Z1591 91),(R Z6529 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2488,Z7333,Z2488,Z2488⟩⟩,⟨⟨(R Z400 u71 71),Z3718,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u54 Z1108 54),Z5156,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u108 Z1853 108),(R Z6739 u71 71),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 (R u54 Z2764 54) 56),(R Z7514 u104 104),(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z622,(R Z4008 u8 8),Z622,Z622⟩,⟨Z1307,Z5851,Z1307,Z1307⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6877 u128 128),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2973 121),Z7757,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z760,Z4468,Z760,Z760⟩,⟨Z1476,Z6235,Z1476,Z1476⟩,⟨Z2330,(R (R Z7067 u71 71) u128 128),Z2330,Z2330⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3550,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z964 91),(R Z4839 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,(R Z6570 u104 104),Z1644,Z1644⟩,⟨(R u116 Z2571 116),Z7368,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3762,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1135,Z5214,Z1135,Z1135⟩,⟨(R u101 Z1896 101),Z6781,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2853 u120 120),Z7552,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z673,Z4140,Z673,Z673⟩,⟨(R u27 Z1364 27),Z5994,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2207,(R Z6931 u128 128),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7806 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z796,Z4564,Z796,Z796⟩,⟨Z1508,Z6296,Z1508,Z1508⟩,⟨Z2374,(R (R Z7094 u71 71) u128 128),Z2374,Z2374⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨Z186,Z3596,Z186,Z186⟩,⟨(R Z1011 u52 52),(R Z4876 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1712,(R Z6623 u104 104),Z1712,Z1712⟩,⟨Z2646,(R Z7410 u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z546 91),Z3835,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1202,Z5462,Z1202,Z1202⟩,⟨(R u37 Z1971 37),(R Z6805 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R Z2884 u52 52) 56),(R Z7659 u128 128),(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨(R u74 Z703 74),Z4252,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1390 91),Z6048,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2263 108),Z6972,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z819,Z4684,Z819,Z819⟩,⟨Z1531,Z6364,Z1531,Z1531⟩,⟨Z2406,(R Z7139 u71 71),Z2406,Z2406⟩,Z3353⟩⟩,⟨⟨⟨Z289,Z3661,Z289,Z289⟩,⟨(R u116 Z1031 116),Z5065,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1799,Z6716,Z1799,Z1799⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7463 u104 104),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3874,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1244,Z5755,Z1244,Z1244⟩,⟨(R u121 Z2106 121),Z6842,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R Z7704 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,Z4348,Z724,Z724⟩,⟨(R u91 Z1422 91),(R Z6100 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R Z7010 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3194⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4766 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1549,(R Z6463 u104 104),Z1549,Z1549⟩,⟨Z2438,Z7297,Z2438,Z2438⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37690 ok37690)
