import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s28730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 12416524453) (lf 9298275989428408090648) (lf 12416524453) (lf 12416524453)) (node (lf 680003) (lf 990890335318802468) (lf 680003) (lf 680003)) (lf 62129722712165)) (node (node (lf 684626317392527492) (lf 3309953) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452263) (lf 9297942726354516951070) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 8117206980551277395980) (lf 6107619411) (lf 6107619411)) (lf 8389566565)) (node (node (lf 10671562903) (lf 107214061240366) (lf 10671562903) (lf 10671562903)) (node (lf 2023609) (lf 1144013269855240244) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 990869991937769486) (lf 1810525) (lf 1810525)) (lf 1139548161054703804)) (node (node (lf 999903581552459918) (lf 1135033563021803622) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 95509714830349899919622172) (lf 16577052686) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1876069) (lf 7231916400593078714404) (lf 1876069) (lf 1876069)) (lf 3195163))) (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 6420241642551826022428) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 990900775847247923) (lf 56630687899719) (lf 56630687899719)) (lf 138554371817644)) (node (node (lf 94567664820356) (lf 1008913529116033048) (lf 94567664820356) (lf 94567664820356)) (node (lf 62126769446953) (lf 9298167911833444024360) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916741) (lf 6936714439023520940044) (lf 14295916741) (lf 14295916741)) (lf 1040503)) (node (node (lf 50031738740763) (lf 1135014320561684532) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543145) (lf 9372062987713613070400) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 8191246166121964421146) (lf 123709890928797) (lf 123709890928797)) (lf 70927023841377)) (node (node (lf 55528894308389) (lf 1116978479159509020) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472877) (lf 882803943590625306) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676933) (lf 8191345257408394657840) (lf 15906676933) (lf 15906676933)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 9297942725255005323292) (lf 11611185293) (lf 11611185293)) (node (lf 12175328519692063621130) (lf 8781280757807751200776) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140203773485231)) (node (node (lf 9731956877) (lf 1144021518205829148) (lf 9731956877) (lf 9731956877)) (node (lf 864788446912512144) (lf 7084387488397454164012) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 118211661586583) (lf 8781532961585907662860) (lf 118211661586583) (lf 118211661586583)) (lf 8389615723)) (node (node (lf 1946378253) (lf 1144021520621748288) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 1135030259722092640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 122057602613296) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926620958785)) (node (node (lf 8412526040113556504708) (lf 102264245649466) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341807) (lf 13154312260) (lf 4228341807) (lf 4228341807)) (node (lf 15504007367) (lf 1062970466929311836) (lf 15504007367) (lf 15504007367)) (lf 3473723))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1008892085954936860) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 9127854088) (lf 1827023) (lf 1827023)) (lf 111830139851395718072385586)) (node (node (lf 1946361875) (lf 1135014319756378152) (lf 1946361875) (lf 1946361875)) (node (lf 134702859493557) (lf 1008900882047959084) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376104027) (lf 107761669537806) (lf 6376104027) (lf 6376104027)) (lf 70926889492573)) (node (node (lf 120958896808090) (lf 1144030866671910996) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723570860085) (lf 16577003528) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 13154385988) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244301)) (node (node (lf 26940786663433) (lf 125353990160484) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 15838666860) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (node (lf 6789194545579406164104) (lf 711654510547943452) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1859779) (lf 98417297588260) (lf 1859779) (lf 1859779)) (lf 62129722662957)) (node (node (lf 756688309946753156) (lf 116561319952468) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 131404458745999) (lf 6862963506918730334248) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 8117261023746805940236) (lf 14698602707) (lf 14698602707)) (lf 7852564533)) (node (node (lf 10671546503) (lf 107214061568046) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 1144019866924679232) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 90170288537626) (lf 53332555767837) (lf 53332555767837)) (lf 2089087)) (node (node (lf 10699552943005363372067) (lf 139651063988336) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557187757) (lf 990890333842407438) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930162274341) (lf 7305793448880598712356) (lf 59930162274341) (lf 59930162274341)) (lf 3326235))) (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 7822194192156302082076) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821735768159698950) (lf 120958292590684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929839)) (node (node (lf 9961593097067773902854) (lf 1144021517937393688) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11216124835161333661736) (lf 1144006672785473576) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16443416773) (lf 7231916387398939181068) (lf 16443416773) (lf 16443416773)) (lf 2089207)) (node (node (lf 85232590957989897410068490) (lf 107214866874426) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 1135030259721961544) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520860) (lf 103365099356196) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023808577)) (node (node (lf 88255274378863047984037892) (lf 1008893187614048286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971869) (lf 12013830180) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369543845) (lf 8117450201319434911804) (lf 15369543845) (lf 15369543845)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 15906218125) (lf 9150422815860589019164) (lf 15906218125) (lf 15906218125)) (node (lf 1794243) (lf 84671522357256) (lf 1794243) (lf 1794243)) (lf 1144045712696983726)) (node (node (lf 97316510998665) (lf 107212987826206) (lf 97316510998665) (lf 97316510998665)) (node (lf 483379) (lf 9297996777246626889772) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 891789700623810572) (lf 15101255833) (lf 15101255833)) (lf 17114833147)) (node (node (lf 51129237069837) (lf 125357412614216) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107355) (lf 1144039658134306916) (lf 12685107355) (lf 12685107355)) (node (lf 123710025195735) (lf 107764756545596) (lf 123710025195735) (lf 123710025195735)) (lf 3162371)) (node (node (lf 3154452519) (lf 1144016569598197818) (lf 3154452519) (lf 3154452519)) (node (lf 8523341871) (lf 13288529990) (lf 8523341871) (lf 8523341871)) (lf 9076870067985174806694) (lf 3309885))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 61027123601455) (lf 9298194926834138529820) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040714439) (lf 7305703361494888349704) (lf 16040714439) (lf 16040714439)) (lf 2007251)) (node (node (lf 5704491033) (lf 878304193461829676) (lf 5704491033) (lf 5704491033)) (node (lf 9002857885867424759972) (lf 1135001672419770412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 129751902421006) (lf 6376087579) (lf 6376087579)) (lf 68726792364093)) (node (node (lf 34636696870927) (lf 1026943873429831776) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977645) (lf 98415418540040) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321437) (lf 130855172161606) (lf 15101321437) (lf 15101321437)) (lf 3162383)) (node (node (lf 89462576903014139050622984) (lf 9150368770466037219352) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11806492703664705568816) (lf 15972884590) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 8255299691) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3293533) (lf 286739) (lf 286739)) (node (lf 15772115119) (lf 6420223628153316507676) (lf 15772115119) (lf 15772115119)) (node (lf 11953940559313576148996) (lf 891809487940640816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13429734148749317144620)) (node (node (lf 1155085) (lf 13087408240) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 9297933724652820332584) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995625029) (lf 103363488743436) (lf 51132995625029) (lf 51132995625029)) (lf 16712114357)) (node (node (lf 1677910025) (lf 878304193998700596) (lf 1677910025) (lf 1677910025)) (node (lf 2023591) (lf 9150593972437638709312) (lf 2023591) (lf 2023591)) (node (lf 12839366271999406669852) (lf 108861986488346) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140203773386943)) (node (node (lf 1859747) (lf 756690508969213980) (lf 1859747) (lf 1859747)) (node (lf 139100906021045) (lf 98415821193230) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382180388) (lf 8781532974780047196196) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309861))) (node (node (node (lf 73733) (lf 3539303) (lf 73733) (lf 73733)) (node (lf 59927477723149) (lf 9150359765465805717532) (lf 59927477723149) (lf 59927477723149)) (node (lf 1035945575395639430) (lf 76974940848136) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129856700463)) (node (node (lf 96216999387271) (lf 1008913529384468508) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524493969) (lf 9150368781461153497132) (lf 97318524493969) (lf 97318524493969)) (node (lf 52232641470535) (lf 8781442889593360089100) (lf 52232641470535) (lf 52232641470535)) (lf 1693423836756623476)) (node (node (lf 102815008776339) (lf 954870336271843392) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526441) (lf 138546787516488) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034775) (lf 122056797306916) (lf 53332690034775) (lf 53332690034775)) (lf 70926889590897)) (node (node (lf 125905692598437) (lf 837764098355052588) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 12013928496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705543946405) (lf 8707755023276515573828) (lf 134705543946405) (lf 134705543946405)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511117) (lf 864776897878818844) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 96766150443016) (lf 1695823) (lf 1695823)) (lf 9372022478413690945710)) (node (node (lf 792713258540826760) (lf 878300894658461736) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1532083) (lf 94565516771372) (lf 1532083) (lf 1532083)) (node (lf 16711852185) (lf 999876091680899084) (lf 16711852185) (lf 16711852185)) (lf 17114816747)) (node (node (lf 6241624093) (lf 138551552344136) (lf 6241624093) (lf 6241624093)) (node (lf 16845856923) (lf 9372081032898448162936) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862815) (lf 129754989428796) (lf 140202833862815) (lf 140202833862815)) (lf 3326211)) (node (node (lf 11342766243) (lf 138548129792072) (lf 11342766243) (lf 11342766243)) (node (lf 12953575583) (lf 14764925020) (lf 12953575583) (lf 12953575583)) (lf 16711983273) (lf 3408193))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 9298275991627431346204) (lf 11879702695) (lf 11879702695)) (node (lf 16040714383) (lf 8191237149027105013768) (lf 16040714383) (lf 16040714383)) (lf 2056419)) (node (node (lf 10182981046451145162756) (lf 1008913530458210348) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 466967) (lf 9372080991117006307372) (lf 466967) (lf 466967)) (node (lf 16846135515) (lf 8117306060842591354894) (lf 16846135515) (lf 16846135515)) (lf 139105067180253)) (node (node (lf 87421577519247) (lf 1135030264486920288) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311917) (lf 1112496869495832588) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 130856648556636) (lf 6913040483) (lf 6913040483)) (lf 3293455)) (node (node (lf 10920724719606218145800) (lf 9298023787849274884120) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 869299194305118384) (lf 1048695) (lf 869299194305118384) (lf 869299194305118384)) (lf 16846266603) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 128655344107682) (lf 8264898035527627112476) (lf 128655344107682) (lf 128655344107682)) (node (lf 116561454579844) (lf 891816085010481203) (lf 116561454579844) (lf 116561454579844)) (lf 139104127639725)) (node (node (lf 9887652997285959254020) (lf 878294296514854936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62126769446959) (lf 9371810772940340330536) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820741) (lf 122055186694156) (lf 6241820741) (lf 6241820741)) (lf 16443547861)) (node (node (lf 12416393353) (lf 1008913530995081268) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 1116998268758130752) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 130852219371546) (lf 139103322218715) (lf 139103322218715)) (lf 1148553160883421374)) (node (node (lf 55528357404707) (lf 954848892573876252) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557138605) (lf 10335739930) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497681093) (lf 7231970450385677025328) (lf 130307497681093) (lf 130307497681093)) (lf 3424553))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 12685025453) (lf 7084333436405832597532) (lf 12685025453) (lf 12685025453)) (node (lf 745551) (lf 7231754255613330292744) (lf 745551) (lf 745551)) (lf 110620845065368920025317422)) (node (node (lf 927828394321764486) (lf 1116978477548142603) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751733905) (lf 8264952087519248678956) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038163) (lf 7305793435686459179020) (lf 14967038163) (lf 14967038163)) (lf 2040053)) (node (node (lf 981886983952629915) (lf 1035935129564659776) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622825) (lf 1144052852273938504) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 103365904662576) (lf 69825498701855) (lf 69825498701855)) (lf 70926889525313)) (node (node (lf 6641602578041397330052) (lf 94567664582700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 12617932860) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 8781641079862801956934) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522871))) (node (node (node (lf 1543626759) (lf 3506547) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884133) (lf 9298113862040845713436) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 120955406614536) (lf 7449862223) (lf 7449862223)) (lf 70926084186161)) (node (node (lf 10403111059) (lf 1008913530189774888) (lf 10403111059) (lf 10403111059)) (node (lf 3825639461) (lf 8265096202707324796972) (lf 3825639461) (lf 3825639461)) (node (lf 136353804877976) (lf 7305604285601620901902) (lf 136353804877976) (lf 136353804877976)) (lf 16846119099)) (node (node (lf 121508719730843) (lf 1035944475614822484) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 693629112828510216) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 120959433146436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227913)) (node (node (lf 15503581351) (lf 1144030863249358932) (lf 15503581351) (lf 15503581351)) (node (lf 17114325179) (lf 14899142750) (lf 17114325179) (lf 17114325179)) (lf 136354878750888) (lf 3195205))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 7084324430306089467934) (lf 131403519221927) (lf 131403519221927)) (node (lf 1687696) (lf 8781541966586139164680) (lf 1687696) (lf 1687696)) (lf 9224480056518695862450)) (node (node (lf 2080579607) (lf 1135014320024813612) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 9297996781644673400884) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 8707655914397899292686) (lf 14967070875) (lf 14967070875)) (lf 139104664527037)) (node (node (lf 122608365592719) (lf 1117018065000661092) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810909) (lf 693632411363393550) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 14899216478) (lf 15504023779) (lf 15504023779)) (lf 3277077)) (node (node (lf 101716705222821) (lf 9298167903037351002136) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115490054320) (lf 882803944261713956) (lf 106115490054320) (lf 106115490054320)) (lf 1958123) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 11342749833) (lf 6346391615862070296604) (lf 11342749833) (lf 11342749833)) (node (lf 1614019) (lf 1112510065246175268) (lf 1614019) (lf 1614019)) (lf 68726792478821)) (node (node (lf 756683911430455428) (lf 13086818315) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12819226767) (lf 9298194927933650157598) (lf 12819226767) (lf 12819226767)) (node (lf 102157552558725185994768402) (lf 639588121490604044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8389566549)) (node (node (lf 10268893319) (lf 954870335063883822) (lf 10268893319) (lf 10268893319)) (node (lf 1564851) (lf 9298023806540972556346) (lf 1564851) (lf 1564851)) (node (lf 53332555817045) (lf 999877191192526862) (lf 53332555817045) (lf 53332555817045)) (lf 1139548161054572732)) (node (node (lf 999903581552427150) (lf 1144040762276560998) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 95509714816837451367415836) (lf 738668407637180430) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930162520133) (lf 8707655926492527198244) (lf 59930162520133) (lf 59930162520133)) (lf 3244315))) (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 6641602571436743295004) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821735768226848834) (lf 108860241657907) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1135037413930598572)) (node (node (lf 94568470151309) (lf 107212585173016) (lf 94568470151309) (lf 94568470151309)) (node (lf 11216124826914795126824) (lf 9371954888128416448552) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510330785989) (lf 7231862344203410636812) (lf 121510330785989) (lf 121510330785989)) (lf 974951)) (node (node (lf 85232590831888008332066826) (lf 1144021519816441908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 9372081002112122585152) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 8707755000186771390490) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841345)) (node (node (lf 55528894341157) (lf 1134992877669023772) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472861) (lf 1112496870435356698) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 8707854091473201627184) (lf 15906676901) (lf 15906676901)) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 9371729701549977747484) (lf 15906218149) (lf 15906218149)) (node (lf 1695939) (lf 630578723212591112) (lf 1695939) (lf 1695939)) (lf 140203773452463)) (node (node (lf 97316511015049) (lf 878300893987373086) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 7822257251347178405932) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101255893) (lf 882782501369053196) (lf 15101255893) (lf 15101255893)) (lf 8389615675)) (node (node (lf 4093878299) (lf 116561319460936) (lf 4093878299) (lf 4093878299)) (node (lf 11585104750433446281242) (lf 1144037459111051360) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 105784551419033653416149022) (lf 129754184122416) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926084087873)) (node (node (lf 8412526040113757855876) (lf 1008908580776837178) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341791) (lf 16577495108) (lf 4228341791) (lf 4228341791)) (node (lf 16040911047) (lf 1071977666184069212) (lf 16040911047) (lf 16040911047)) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 9150593952646429409308) (lf 26941189316623) (lf 26941189316623)) (node (lf 1958095) (lf 8191093033839028895752) (lf 1958095) (lf 1958095)) (lf 2023669)) (node (node (lf 5704458259) (lf 1144021519011135528) (lf 5704458259) (lf 5704458259)) (node (lf 134702591025317) (lf 9298167914032467279916) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869907) (lf 108861181181966) (lf 6241869907) (lf 6241869907)) (lf 70926889492541)) (node (node (lf 120958896808076) (lf 117660831318102) (lf 120958896808076) (lf 120958896808076)) (node (lf 33539064438813) (lf 806234502379896840) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371950412022486253726) (lf 120959567364166) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260685)) (node (node (lf 31339370061861) (lf 1135032460087623780) (lf 31339370061861) (lf 31339370061861)) (node (lf 70922862583857) (lf 16577822828) (lf 70922862583857) (lf 70922862583857)) (lf 7315742819) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3195229) (lf 286727) (lf 286727)) (node (lf 12550791341) (lf 9297870667660967264284) (lf 12550791341) (lf 12550791341)) (node (lf 1613893) (lf 135800692932644) (lf 1613893) (lf 1613893)) (lf 68727060930605)) (node (node (lf 106507) (lf 123158389719136) (lf 106507) (lf 106507)) (node (lf 8781505959783715618958) (lf 7822194198753371848744) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 8781343810401557757964) (lf 14430134419) (lf 14430134419)) (lf 16980582645)) (node (node (lf 14429642887) (lf 1116999921649516590) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 9298113881832055013440) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 96767358402586) (lf 68725987057693) (lf 68725987057693)) (lf 70927023726687)) (node (node (lf 11208532131) (lf 1135043458626453624) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187741) (lf 999897533097164814) (lf 106115557187741) (lf 106115557187741)) (node (lf 13134604257418382426148) (lf 8117450188125295378468) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3359011))) (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 33538124849165) (lf 7895981168451274506268) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575865442498) (lf 135804585246814) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 69826572574823)) (node (node (lf 9961593105863866925062) (lf 878300893853155356) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751783085) (lf 9298275998224501112872) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206597) (lf 7305703363693911605260) (lf 134705007206597) (lf 134705007206597)) (lf 2023655)) (node (node (lf 102815008792731) (lf 1135014320964337722) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 1144037459110920264) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763703452) (lf 107763145932836) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023743073)) (node (node (lf 88255274414894044026257412) (lf 1116979578671136798) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 11006828580) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079493) (lf 8781532987974186729532) (lf 134706081079493) (lf 134706081079493)) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 9297996768450533867548) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925315) (lf 7305604282303086018568) (lf 1925315) (lf 1925315)) (lf 1076488969238724782)) (node (node (lf 9731940489) (lf 1135014319085289502) (lf 9731940489) (lf 9731940489)) (node (lf 417827) (lf 9371783753541599313964) (lf 417827) (lf 417827)) (node (lf 16711868569) (lf 8707854071681992327180) (lf 16711868569) (lf 16711868569)) (lf 16980599019)) (node (node (lf 51131384569883) (lf 126456924258376) (lf 51131384569883) (lf 51131384569883)) (node (lf 16845873339) (lf 1135043453861691504) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862875) (lf 108864268189756) (lf 140202833862875) (lf 140202833862875)) (lf 3195139)) (node (node (lf 6912548903) (lf 1135012668878323776) (lf 6912548903) (lf 6912548903)) (node (lf 8523341855) (lf 16577511494) (lf 8523341855) (lf 8523341855)) (lf 16711999717) (lf 3326269))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 1116978477548830748) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 8117360100739585015816) (lf 13893165199) (lf 13893165199)) (lf 2007219)) (node (node (lf 5704687641) (lf 878307491996762156) (lf 5704687641) (lf 5704687641)) (node (lf 1098981675520925874) (lf 1144008871808729132) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 104576584825608357357961242) (lf 130851414065166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658419772)) (node (node (lf 52228882915343) (lf 123158389456992) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 12013633548) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321437) (lf 13288603718) (lf 15101321437) (lf 15101321437)) (lf 3211535)) (node (node (lf 10920724719606218145828) (lf 9297942723055982067736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421873) (lf 16577839214) (lf 106115691421873) (lf 106115691421873)) (lf 13355992209000642732130) (lf 3424585)))) (node (node (node (node (lf 548899) (lf 3342685) (lf 548899) (lf 548899)) (node (lf 102266259734690) (lf 6862945485923151052828) (lf 102266259734690) (lf 102266259734690)) (node (lf 97926681115941660810297348) (lf 990888681219186736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13429788193594314407980)) (node (node (lf 1206980094170578948) (lf 136352529252472) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695688749) (lf 9371720700947792756776) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241820755) (lf 107761535320076) (lf 6241820755) (lf 6241820755)) (lf 16980549861)) (node (node (lf 3825410057) (lf 878307492533633076) (lf 3825410057) (lf 3825410057)) (node (lf 2023575) (lf 9298167925027583557696) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861148) (lf 120956614574106) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1148555360443678942)) (node (node (lf 1351717) (lf 774704907478728732) (lf 1351717) (lf 1351717)) (node (lf 103916399599773) (lf 78073916481550) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676963) (lf 891802894763343908) (lf 15906676963) (lf 15906676963)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3441003) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865974057410596) (lf 9297933718055750565916) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 40136939708425) (lf 6051162634893771505672) (lf 40136939708425) (lf 40136939708425)) (lf 69826438291503)) (node (node (lf 96217938927759) (lf 1026927927893983260) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783057) (lf 6862999537914772619308) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248672278) (lf 792710508821479436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 13872528070710259515448)) (node (node (lf 120409073901723) (lf 963877535526600768) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 139646433361992) (lf 12953526425) (lf 12953526425)) (node (lf 53332690034719) (lf 129753378816036) (lf 53332690034719) (lf 53332690034719)) (lf 70926889590881)) (node (node (lf 125906229469349) (lf 94567664255020) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401632412) (lf 11812134960) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003074083391570215076) (lf 8781541999571487998020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3391859) (lf 1543577607) (lf 1543577607)) (node (lf 130304812916909) (lf 9150449837458353291292) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 103363220307976) (lf 6375989319) (lf 6375989319)) (lf 70926084202605)) (node (node (lf 1204243) (lf 878307491728326696) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1135001672419442732) (lf 1466531) (lf 1466531)) (node (lf 16711950489) (lf 1062926486464200716) (lf 16711950489) (lf 16711950489)) (lf 17114816731)) (node (node (lf 51131384569869) (lf 139651063988296) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 2023475) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612375) (lf 130854501072956) (lf 140202699612375) (lf 140202699612375)) (lf 3383707)) (node (node (lf 11745435815) (lf 139647641436232) (lf 11745435815) (lf 11745435815)) (node (lf 17114341567) (lf 16577691740) (lf 17114341567) (lf 17114341567)) (lf 16644882660) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243183) (lf 9372062967922403770396) (lf 12819243183) (lf 12819243183)) (node (lf 15101190289) (lf 8117459179931387346952) (lf 15101190289) (lf 15101190289)) (lf 2056403)) (node (node (lf 10182981059645553180690) (lf 1026927928967725100) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 516135) (lf 9298023799943902789678) (lf 516135) (lf 516135)) (node (lf 14832853147) (lf 8707601871202370748430) (lf 14832853147) (lf 14832853147)) (lf 139105067180221)) (node (node (lf 105014032031887) (lf 1144037459110920259) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311901) (lf 891811141905858572) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181475939) (lf 14764998748) (lf 7181475939) (lf 7181475939)) (lf 3326223)) (node (node (lf 92919941079177) (lf 9371810764144247308312) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624304824) (lf 2023552) (lf 106115624304824) (lf 106115624304824)) (lf 1941739) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 128655344124066) (lf 756690506821730332) (lf 128655344124066) (lf 128655344124066)) (node (lf 125357547602052) (lf 990895278289027123) (lf 125357547602052) (lf 125357547602052)) (lf 139104127590573)) (node (node (lf 95118293082253) (lf 878297595049787416) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605737) (lf 8265096200508301541416) (lf 35737416605737) (lf 35737416605737)) (node (lf 7852433477) (lf 129751768203276) (lf 7852433477) (lf 7852433477)) (lf 16443547829)) (node (node (lf 101165338640520) (lf 1026927929504596020) (lf 101165338640520) (lf 101165338640520)) (node (lf 3825639465) (lf 1135012667536048192) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 10335813658) (lf 123709890977949) (lf 123709890977949)) (lf 9408965512754617893054)) (node (node (lf 29140078370853) (lf 1008892088102420508) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138589) (lf 16577151002) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681061) (lf 8707709976285125509168) (lf 130307497681061) (lf 130307497681061)) (lf 3457321))) (node (node (node (lf 4630618117) (lf 3260781) (lf 4630618117) (lf 4630618117)) (node (lf 11879686285) (lf 8486285986010308657180) (lf 11879686285) (lf 11879686285)) (node (lf 876623) (lf 7305541231908302716936) (lf 876623) (lf 876623)) (lf 110621361578709332567638062)) (node (node (lf 927837190414786694) (lf 1116978477548462108) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 864788446912544936) (lf 810742498443296812) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134471) (lf 8117450174931155845132) (lf 14430134471) (lf 14430134471)) (lf 2039993)) (node (node (lf 981886983818403986) (lf 107215269527616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 1135023662652325972) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 107763951239216) (lf 52232909938719) (lf 52232909938719)) (lf 70926889394241)) (node (node (lf 8412526040113757855906) (lf 1116987275252531244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592315) (lf 12617441340) (lf 4362592315) (lf 4362592315)) (node (lf 13208400238163494748198) (lf 990900778263347270) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 8265105201110486532124) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 122054918258696) (lf 6375989263) (lf 6375989263)) (lf 13577380161132323242032)) (node (node (lf 14161207443) (lf 1026927928699289640) (lf 14161207443) (lf 14161207443)) (node (lf 4094074917) (lf 9150539918246993887276) (lf 4094074917) (lf 4094074917)) (node (lf 136354475983000) (lf 90169483231246) (lf 136354475983000) (lf 136354475983000)) (lf 9372081034554964132026)) (node (node (lf 121508719730829) (lf 116561319690324) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026781) (lf 9127223304) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 122058944790596) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326217)) (node (node (lf 8486285992611741450374) (lf 1008923973939626070) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 16577708126) (lf 12819226783) (lf 12819226783)) (lf 16644882600) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (node (lf 131404458762415) (lf 7822194193255813709854) (lf 131404458762415) (lf 131404458762415)) (node (lf 15034073232) (lf 8191345235418162102280) (lf 15034073232) (lf 15034073232)) (lf 8389599349)) (node (node (lf 5838675991) (lf 1144021519279570988) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 9298023803242437673012) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 8191246159524894654478) (lf 14698569883) (lf 14698569883)) (lf 139104664395965)) (node (node (lf 855771350710796430) (lf 1135032463510175844) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570745373) (lf 9529876494) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772459235) (lf 130857722298476) (lf 15772459235) (lf 15772459235)) (lf 3326229)) (node (node (lf 97318121808009) (lf 1116976278525575192) (lf 97318121808009) (lf 97318121808009)) (node (lf 1597507) (lf 1112496871106445348) (lf 1597507) (lf 1597507)) (lf 1925347) (lf 3342675))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 12416589993) (lf 7895918118056491204636) (lf 12416589993) (lf 12416589993)) (node (lf 1630403) (lf 999897534573559844) (lf 1630403) (lf 1630403)) (lf 59930565189677)) (node (node (lf 756688309476966532) (lf 107213927612460) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16040583343) (lf 1134993975838375966) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 84671790792716) (lf 14430150867) (lf 14430150867)) (lf 8389566517)) (node (node (lf 10671546515) (lf 1008913530592428078) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 105560633049152) (lf 1466535) (lf 1466535)) (node (lf 68725718605909) (lf 8781713106670514438158) (lf 68725718605909) (lf 68725718605909)) (lf 1139548160517701820)) (node (node (lf 1335331) (lf 136352529055856) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899516968988) (lf 846754799298174990) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162520101) (lf 7231970443788607258660) (lf 59930162520101) (lf 59930162520101)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 6862963500321660567580) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 999920075568562268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 138554371768492)) (node (node (lf 94568470126724) (lf 1116999920173121560) (lf 94568470126724) (lf 94568470126724)) (node (lf 11216124835161333678124) (lf 1116985074618597416) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832804037) (lf 8707601870102859120652) (lf 14832804037) (lf 14832804037)) (lf 974935)) (node (node (lf 85232590957989897477251082) (lf 878307492936286266) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 116555749425224) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 891797397205205018) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023808625)) (node (node (lf 88253503491431971867082756) (lf 864777999537930270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103915996946589) (lf 1112511164086730778) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443547845) (lf 8781641067768174051376) (lf 16443547845) (lf 16443547845)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3260783) (lf 11074084997) (lf 11074084997)) (node (lf 12684992653) (lf 7822257242551085383708) (lf 12684992653) (lf 12684992653)) (node (lf 1794255) (lf 78074452492296) (lf 1794255) (lf 1794255)) (lf 140203773255855)) (node (node (lf 9731956873) (lf 878307491057238046) (lf 9731956873) (lf 9731956873)) (node (lf 1466419) (lf 837764096207568940) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 8117459182130410602508) (lf 14430150809) (lf 14430150809)) (lf 8523833435)) (node (node (lf 6241361947) (lf 117660831105096) (lf 6241361947) (lf 6241361947)) (node (lf 11585104751532957909018) (lf 9298276029010826690656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664121374) (lf 130853695766576) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 116061638510497148122693696)) (node (node (lf 1368103) (lf 1116994971833925690) (lf 1368103) (lf 1368103)) (node (lf 8523341883) (lf 13288128563) (lf 8523341883) (lf 8523341883)) (lf 16040911015) (lf 3195197))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 9298167905236374257692) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695887) (lf 738665114269679624) (lf 1695887) (lf 1695887)) (lf 2056437)) (node (node (lf 5704687635) (lf 878297596391964716) (lf 5704687635) (lf 5704687635)) (node (lf 134702859460773) (lf 9150620983040286703660) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255152219) (lf 120955809267726) (lf 8255152219) (lf 8255152219)) (lf 70926889361469)) (node (node (lf 1302559) (lf 1135024766928781398) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 846751500763291656) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 122059079008326) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 26940786647049) (lf 1144039659342381156) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862567473) (lf 15972810803) (lf 70922862567473) (lf 70922862567473)) (lf 8255283307) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3244381) (lf 548871) (lf 548871)) (node (lf 15772115117) (lf 9371657643955939688476) (lf 15772115117) (lf 15772115117)) (node (lf 55531042054213) (lf 846773490995847216) (lf 55531042054213) (lf 55531042054213)) (lf 68726792429613)) (node (node (lf 122891) (lf 125357412974692) (lf 122891) (lf 122891)) (node (lf 1450033) (lf 774711502401011752) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 90169349013516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114405)) (node (node (lf 7895918115861830975622) (lf 1135014320159031342) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 9371900858127027437632) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 103364428267546) (lf 68725718556701) (lf 68725718556701)) (lf 115457138711704186634747966)) (node (node (lf 1351843) (lf 1144050657881211000) (lf 1351843) (lf 1351843)) (node (lf 139101174472891) (lf 1071955127135223822) (lf 139101174472891) (lf 139101174472891)) (node (lf 13134568224772871192612) (lf 8191237164420267802660) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3457315))) (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 8264916049926136627228) (lf 59927477723173) (lf 59927477723173)) (node (lf 963883583311200390) (lf 130853897240686) (lf 963883583311200390) (lf 963883583311200390)) (lf 62129856897071)) (node (node (lf 9961593105864873598986) (lf 878307490923020316) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524526737) (lf 9372062974519473537064) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098999269653364932) (lf 8117360102938608271372) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023639)) (node (node (lf 102814874558611) (lf 1144021520219095098) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 125351842578504) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232471708) (lf 108862657576996) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023743041)) (node (node (lf 88255274414894044227608580) (lf 1134993977180651550) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7084401006900703232156) (lf 16577232932) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079461) (lf 882808889648119868) (lf 134706081079461) (lf 134706081079461)) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 9371783744745506291740) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925339) (lf 693629117995892744) (lf 1925339) (lf 1925339)) (lf 1144045712696787118)) (node (node (lf 11879456909) (lf 774711499381112872) (lf 11879456909) (lf 11879456909)) (node (lf 417811) (lf 864785693971841068) (lf 417811) (lf 417811)) (node (lf 16711950549) (lf 8781641047976964751372) (lf 16711950549) (lf 16711950549)) (lf 16980599003)) (node (node (lf 4093878285) (lf 13087146056) (lf 4093878285) (lf 4093878285)) (node (lf 138001394393243) (lf 1144050653250650224) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862871) (lf 120958896275516) (lf 140202833862871) (lf 140202833862871)) (lf 3227907)) (node (node (lf 6912532515) (lf 125353990062152) (lf 6912532515) (lf 6912532515)) (node (lf 12953575611) (lf 14764703795) (lf 12953575611) (lf 12953575611)) (lf 15504023721) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 1134992876326748188) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845519) (lf 8191147077034557440008) (lf 16040845519) (lf 16040845519)) (lf 2056439)) (node (node (lf 5704687645) (lf 107213927022636) (lf 5704687645) (lf 5704687645)) (node (lf 1098979476296319140) (lf 9298276000423524368428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967087323) (lf 9530507278) (lf 14967087323) (lf 14967087323)) (lf 114852675792889672658288700)) (node (node (lf 52228882882575) (lf 1117015865977405536) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311925) (lf 16577036300) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 122060555403356) (lf 1843423) (lf 1843423)) (lf 3244303)) (node (node (lf 10920688686960707141640) (lf 9371729699350954491928) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115557171377) (lf 1048627) (lf 106115557171377) (lf 106115557171377)) (lf 16040960235) (lf 3490121)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654538801314) (lf 7084306414808068325404) (lf 128654538801314) (lf 128654538801314)) (node (lf 11953940565910645915652) (lf 882808893070671932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13429788191944845590572)) (node (node (lf 1206988890263601156) (lf 138551552508028) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622121) (lf 864783494948585512) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933445) (lf 108861046964236) (lf 5704933445) (lf 5704933445)) (lf 16980549845)) (node (node (lf 1261038683667218440) (lf 107214463893556) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361316282518) (lf 9371954901322555981888) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492372788973043740) (lf 122056126218266) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1148555360443678910)) (node (node (lf 24741763391523) (lf 783712106733486108) (lf 24741763391523) (lf 24741763391523)) (node (lf 139100906021037) (lf 10335182874) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789637) (lf 8191345250811324891172) (lf 15369789637) (lf 15369789637)) (lf 3375401))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865974057410572) (lf 9371720694350722990108) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 180324806475844) (lf 6493884492663606050824) (lf 180324806475844) (lf 180324806475844)) (lf 110621361578709332567834702)) (node (node (lf 113810124972175) (lf 85769423708188) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390276241) (lf 7084360466799689891884) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104419007622332438) (lf 7231970430594467725324) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1693419988264583224)) (node (node (lf 837756402579759250) (lf 1008913531800387648) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 1135043453861691464) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 130852890460196) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849)) (node (node (lf 125906229502117) (lf 954857688666898476) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298010295745849426076) (lf 16577331248) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 8707854102468317904964) (lf 1892455) (lf 1892455)) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3424627) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 85769423749148) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 107761266884616) (lf 7449731143) (lf 7449731143)) (lf 62129856946225)) (node (node (lf 221203) (lf 107213658587176) (lf 221203) (lf 221203)) (node (lf 1466515) (lf 1144008871808401452) (lf 1466515) (lf 1466515)) (node (lf 136354475983060) (lf 1071933685718958092) (lf 136354475983060) (lf 136354475983060)) (lf 17114816699)) (node (node (lf 103914386186381) (lf 963886881576763476) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 135802302988339) (lf 1548349) (lf 1548349)) (node (lf 140202699612319) (lf 12617515068) (lf 140202699612319) (lf 140202699612319)) (lf 3178761)) (node (node (lf 15503532199) (lf 116557897138260) (lf 15503532199) (lf 15503532199)) (node (lf 12819325103) (lf 14898937907) (lf 12819325103) (lf 12819325103)) (lf 136354878750888) (lf 3547567))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879702671) (lf 9372080982320913285148) (lf 11879702671) (lf 11879702671)) (node (lf 1835214) (lf 8191246156226359771144) (lf 1835214) (lf 1835214)) (lf 2056371)) (node (node (lf 10182981059645553131524) (lf 107213927350316) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 516119) (lf 1008901981559586862) (lf 516119) (lf 516119)) (node (lf 14967070931) (lf 8781388847497343172622) (lf 14967070931) (lf 14967070931)) (lf 139105067049149)) (node (node (lf 122606218076303) (lf 1144037463741677664) (lf 122606218076303) (lf 122606218076303)) (node (lf 33538661785629) (lf 999876089398845452) (lf 33538661785629) (lf 33538661785629)) (node (lf 6778806307) (lf 129757271130206) (lf 6778806307) (lf 6778806307)) (lf 3195157)) (node (node (lf 11342766245) (lf 1008889886931681304) (lf 11342766245) (lf 11342766245)) (node (lf 106115624304816) (lf 792723697793630244) (lf 106115624304816) (lf 106115624304816)) (lf 16040943843) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 9150341751067296202780) (lf 1417261) (lf 1417261)) (node (lf 1026937276495052932) (lf 891820490371940420) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 138554371817700)) (node (node (lf 774704907479523460) (lf 878307490654584856) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 62125695672361) (lf 9298113868637915480104) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308438262509879364) (lf 130851279847436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16443416757)) (node (node (lf 1269787) (lf 107214464221236) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 1144019866925006912) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766813) (lf 7231970438291049119770) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841401)) (node (node (lf 24741763391493) (lf 1026906486611935260) (lf 24741763391493) (lf 24741763391493)) (node (lf 139101174472885) (lf 738675004706947098) (lf 139101174472885) (lf 139101174472885)) (node (lf 125909316706469) (lf 7305793455477668479024) (lf 125909316706469) (lf 125909316706469)) (lf 3391789))) (node (node (node (lf 303109) (lf 3309933) (lf 303109) (lf 303109)) (node (lf 15906250925) (lf 783712104586002460) (lf 15906250925) (lf 15906250925)) (node (lf 876611) (lf 8117197971152999383048) (lf 876611) (lf 876611)) (lf 110621361578709332299202606)) (node (node (lf 927837191354318991) (lf 1116999920441557020) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 797232803100295312) (lf 9297969755648862617644) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14967038151) (lf 8191237151226128269324) (lf 14967038151) (lf 14967038151)) (lf 2056315)) (node (node (lf 981886983952621714) (lf 1116999922857476160) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11584834534455804051482) (lf 1144030862041284692) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 69825364451359) (lf 108863462883376) (lf 69825364451359) (lf 69825364451359)) (lf 70926621089889)) (node (node (lf 8412490009117514285188) (lf 1135001673762045996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 13153894451) (lf 4362592303) (lf 4362592303)) (node (lf 13208400242012120989734) (lf 8707863110767084290118) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 9298122869240100470812) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 129751499767816) (lf 7449731087) (lf 7449731087)) (lf 958563)) (node (node (lf 14161240211) (lf 107213658914856) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 9298113870836938735660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136354475966616) (lf 96766553096206) (lf 136354475966616) (lf 136354475966616)) (lf 2072701)) (node (node (lf 103364630364300) (lf 1117009268907638868) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723839311931) (lf 12013600776) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 129755526299716) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178765)) (node (node (lf 1384489) (lf 1144031962760986710) (lf 1384489) (lf 1384489)) (node (lf 17114325167) (lf 15838576691) (lf 17114325167) (lf 17114325167)) (lf 16644866216) (lf 3260741))) (node (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403519221903) (lf 774706004842872862) (lf 131403519221903) (lf 131403519221903)) (node (lf 1835152) (lf 990866693402886152) (lf 1835152) (lf 1835152)) (lf 8121131093)) (node (node (lf 5838725143) (lf 878300895061114926) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 1144013269854912564) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 8707854072781503954958) (lf 16846119067) (lf 16846119067)) (lf 139104127525053)) (node (node (lf 999886538786652302) (lf 1144039662764933220) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 95507501207548606221221916) (lf 12013649934) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 15838740588) (lf 15772475619) (lf 15772475619)) (lf 3424537)) (node (node (lf 11879653541) (lf 1134990677303492632) (lf 11879653541) (lf 11879653541)) (node (lf 565315) (lf 891802890870874148) (lf 565315) (lf 565315)) (lf 2056427) (lf 3391829))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 11879653513) (lf 8264852999531353325596) (lf 11879653513) (lf 11879653513)) (node (lf 1728707) (lf 1112511164757819428) (lf 1728707) (lf 1728707)) (lf 68727060930661)) (node (node (lf 756688309946753158) (lf 13087408200) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16040452239) (lf 9372080983420424912926) (lf 16040452239) (lf 16040452239)) (node (lf 14698586323) (lf 7231817308207136849932) (lf 14698586323) (lf 14698586323)) (lf 7852564565)) (node (node (lf 14429642899) (lf 1026927929101942830) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 1135012667535720512) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 1062927585975828494) (lf 68725987057749) (lf 68725987057749)) (lf 1139544861982818492)) (node (node (lf 2617548835) (lf 138551552344176) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187765) (lf 882803942785318926) (lf 106115557187765) (lf 106115557187765)) (node (lf 64328745918533) (lf 8707709969688055742500) (lf 64328745918533) (lf 64328745918533)) (lf 3293467))) (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 59927477755949) (lf 7084324429206577840156) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217785703672605851654) (lf 1071977669606621276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999)) (node (node (lf 1171471) (lf 1135014318682636312) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678120) (lf 1134999473396514856) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443482325) (lf 738667313292935180) (lf 16443482325) (lf 16443482325)) (lf 2040055)) (node (node (lf 85232590957988797898440714) (lf 954870335869190202) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 1117015860944044104) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 96768029491236) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023808609)) (node (node (lf 88255274414894044227608610) (lf 963857191340261406) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100905971885) (lf 11006271524) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547813) (lf 7305793462074738245692) (lf 16443547813) (lf 16443547813)) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 15906349229) (lf 837755300114546716) (lf 15906349229) (lf 15906349229)) (node (lf 1925327) (lf 639585922467348488) (lf 1925327) (lf 1925327)) (lf 1144045712696983758)) (node (node (lf 11879456911) (lf 954870333990141982) (lf 11879456911) (lf 11879456911)) (node (lf 434227) (lf 9150422824656682041388) (lf 434227) (lf 434227)) (node (lf 16711950551) (lf 8781541968785162420236) (lf 16711950551) (lf 16711950551)) (lf 8523833403)) (node (node (lf 33537051025421) (lf 123158389325896) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819341499) (lf 9372063005305799114848) (lf 12819341499) (lf 12819341499)) (node (lf 105785658223678075989245982) (lf 11812208688) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 116061638501487749844697152)) (node (node (lf 2751782947) (lf 1135009370343440442) (lf 2751782947) (lf 2751782947)) (node (lf 4228243487) (lf 13289021510) (lf 4228243487) (lf 4228243487)) (lf 15503777959) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994319) (lf 9371954881531346681884) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966972615) (lf 7231916385199915925512) (lf 14966972615) (lf 14966972615)) (lf 2007267)) (node (node (lf 3557007385) (lf 878300894926897196) (lf 3557007385) (lf 3557007385)) (node (lf 846777897163571364) (lf 1116987273641852972) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869851) (lf 122055320911886) (lf 6241869851) (lf 6241869851)) (lf 68727329366109)) (node (node (lf 17044242358287) (lf 1144031966183538774) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 891787497708085256) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 129755660517446) (lf 70925010329693) (lf 70925010329693)) (lf 3326221)) (node (node (lf 31339370061833) (lf 138548129792112) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806492703664705601592) (lf 15973376110) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7449960547) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3277149) (lf 286731) (lf 286731)) (node (lf 12550791331) (lf 6346436651858344083484) (lf 12550791331) (lf 12550791331)) (node (lf 11953868501719538221060) (lf 882803945067020336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13429788193594314408036)) (node (node (lf 221195) (lf 9664593987) (lf 221195) (lf 221195)) (node (lf 26941189365801) (lf 9150359772062875484200) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 96766418878476) (lf 1744981) (lf 1744981)) (lf 16712114389)) (node (node (lf 1253401) (lf 1144021519413788718) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 1008911877164236864) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861204) (lf 107762474844186) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 115457138711704186634616894)) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 103916399665309) (lf 78073915924494) (lf 103916399665309) (lf 103916399665309)) (node (lf 13134604253569890156580) (lf 8707745998485074772004) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 774704905331245084) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035941177349128326) (lf 5682227753418909384712) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826572574767)) (node (node (lf 81605370723245044522893318) (lf 954870333855924252) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106114751783081) (lf 9372080988917983051816) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 8191147079233580695564) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 120409073885339) (lf 107215269199936) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 136347495825480) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 120957285662756) (lf 1826911) (lf 1826911)) (lf 70927023611969)) (node (node (lf 99517413531813) (lf 1144001176435408926) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 11811577904) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497435301) (lf 8117459212916736180292) (lf 130307497435301) (lf 130307497435301)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 8265006121918684200988) (lf 130304007577765) (lf 130304007577765)) (node (lf 128657491869890) (lf 90169080578056) (lf 128657491869890) (lf 128657491869890)) (lf 1144045712428351662)) (node (node (lf 11879456905) (lf 878296496611885096) (lf 11879456905) (lf 11879456905)) (node (lf 1482931) (lf 9298023798844391161900) (lf 1482931) (lf 1482931)) (node (lf 15101239449) (lf 8781650055176219508748) (lf 15101239449) (lf 15101239449)) (lf 16980598971)) (node (node (lf 6241361933) (lf 136352529055816) (lf 6241361933) (lf 6241361933)) (node (lf 12819325083) (lf 1144052852273938544) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862863) (lf 122058407919676) (lf 140202833862863) (lf 140202833862863)) (lf 3252619)) (node (node (lf 6912598055) (lf 9664593992) (lf 6912598055) (lf 6912598055)) (node (lf 12953575599) (lf 14765416540) (lf 12953575599) (lf 12953575599)) (lf 16711999657) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567662002214) (lf 1144000075715706908) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 7305793433487435923464) (lf 14966972559) (lf 14966972559)) (lf 2023603)) (node (node (lf 10182836931263069306884) (lf 954870334929666092) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1098981675319574692) (lf 9372062976718496792620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832853203) (lf 7231862345302922264590) (lf 14832853203) (lf 14832853203)) (lf 114852565098911132447113276)) (node (node (lf 52231030431759) (lf 1135030259721961539) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221912093) (lf 806234502648332300) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843421) (lf 129757136912476) (lf 1843421) (lf 1843421)) (lf 3260687)) (node (node (lf 10920724715757726105608) (lf 864774698855563288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 869299194305118384) (lf 1466496) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906726115) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (node (lf 128655344124076) (lf 7822176177757792567324) (lf 128655344124076) (lf 128655344124076)) (node (lf 125358554259650) (lf 1112496872717058108) (lf 125358554259650) (lf 125358554259650)) (lf 13429788193594314358828)) (node (node (lf 1206988891270258698) (lf 878287699444989976) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 62125695688745) (lf 9298023796645367906344) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045637) (lf 120955675049996) (lf 64327672045637) (lf 64327672045637)) (lf 16980549813)) (node (node (lf 10268893321) (lf 954870335466537012) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 9371972915721065496640) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 129752707727386) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1148555360443547838)) (node (node (lf 55528088969251) (lf 85771571232796) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021021) (lf 12013748250) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789605) (lf 8781641061171104284708) (lf 15369789605) (lf 15369789605)) (lf 3408169))) (node (node (node (lf 106501) (lf 3195245) (lf 106501) (lf 106501)) (node (lf 11879686309) (lf 6862972507520915324956) (lf 11879686309) (lf 11879686309)) (node (lf 180324806459400) (lf 6936606350433440595976) (lf 180324806459400) (lf 180324806459400)) (lf 110621361578709332567834670)) (node (node (lf 783713206245908614) (lf 107212853608476) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751766673) (lf 810742495758942252) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248573974) (lf 8707709956493916209164) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1693423836756623416)) (node (node (lf 981871590655615122) (lf 1026927930309902400) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416524441) (lf 1144050653250650184) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 11006902308) (lf 53332690001951) (lf 53332690001951)) (lf 70926889525345)) (node (node (lf 125906229436549) (lf 1026915282704957484) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808193998979228) (lf 12616958003) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029808365639) (lf 8781641078763290329156) (lf 61029808365639) (lf 61029808365639)) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3473779) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 9150539909450900865052) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 108860778528776) (lf 5302181903) (lf 5302181903)) (lf 70926084202545)) (node (node (lf 679955) (lf 954870334661230632) (lf 679955) (lf 679955)) (node (lf 1482805) (lf 7896161321232462676012) (lf 1482805) (lf 1482805)) (node (lf 123159665344664) (lf 84671925010446) (lf 123159665344664) (lf 123159665344664)) (lf 16846250171)) (node (node (lf 121506572230797) (lf 1008922877850550356) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026805) (lf 806221308240166920) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 108864805060676) (lf 140202699579551) (lf 140202699579551)) (lf 3211529)) (node (node (lf 11745419399) (lf 1135023663994601556) (lf 11745419399) (lf 11745419399)) (node (lf 12819325087) (lf 14899634270) (lf 12819325087) (lf 12819325087)) (lf 15436906664) (lf 3178821))) (node (node (node (lf 9740205143286557491204) (lf 3359103) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040468655) (lf 6346436652957855711262) (lf 16040468655) (lf 16040468655)) (node (lf 15034073232) (lf 8707754990291166740488) (lf 15034073232) (lf 15034073232)) (lf 1859763)) (node (node (lf 10182981059645553180676) (lf 1116999921515298860) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 93696104730989123072213014) (lf 7084387492795500675124) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 738668412804562958) (lf 16846151899) (lf 16846151899)) (lf 139104664527069)) (node (node (lf 122606218043535) (lf 125357412712548) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810925) (lf 1071955127001006092) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181492323) (lf 130856782774366) (lf 7181492323) (lf 7181492323)) (lf 3227925)) (node (node (lf 11879653543) (lf 9150593950447406153752) (lf 11879653543) (lf 11879653543)) (node (lf 106115624272048) (lf 846766893926080548) (lf 106115624272048) (lf 106115624272048)) (lf 16846282987) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 9297915703657241051164) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 1062957276212330564) (lf 1630279) (lf 1630279)) (lf 130307833233580)) (node (node (lf 85771571798148) (lf 107212584845336) (lf 85771571798148) (lf 85771571798148)) (node (lf 62126769446957) (lf 9150593959243499175976) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804051) (lf 9396289548) (lf 14832804051) (lf 14832804051)) (lf 991351)) (node (node (lf 32437673631771) (lf 1116999922052169780) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 9298276011418640646208) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 8191237158922709663770) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841393)) (node (node (lf 55528357437477) (lf 85771571560476) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557073053) (lf 846761396367941658) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 8707746005082144538672) (lf 16443613413) (lf 16443613413)) (lf 3457325))) (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (node (lf 12684992677) (lf 9150368772665060474908) (lf 12684992677) (lf 12684992677)) (node (lf 876635) (lf 8190984947447971807240) (lf 876635) (lf 876635)) (lf 140203773485287)) (node (node (lf 927837191354310790) (lf 1135014318951071772) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 864788446912544912) (lf 9371756731943835041836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430036119) (lf 8707745985290935238668) (lf 14430036119) (lf 14430036119)) (lf 8523849851)) (node (node (lf 1286173) (lf 1135014321366990912) (lf 1286173) (lf 1286173)) (node (lf 11585104751533025091634) (lf 1117015860944175200) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364418591) (lf 120958090969136) (lf 69825364418591) (lf 69825364418591)) (lf 70926621089857)) (node (node (lf 8412526037914533249156) (lf 95667175882798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 13154803780) (lf 8523358271) (lf 8523358271)) (node (lf 16040911075) (lf 8781713137456840015942) (lf 16040911075) (lf 16040911075)) (lf 3440955))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 9371909845535072895004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695943) (lf 130851011411976) (lf 1695943) (lf 1695943)) (lf 811091)) (node (node (lf 945853788618670227) (lf 1116999921246863400) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916265447589) (lf 9371900847131911159852) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 103363622961166) (lf 1794139) (lf 1794139)) (lf 68727732019293)) (node (node (lf 120956816408716) (lf 1135023667417153620) (lf 120956816408716) (lf 120956816408716)) (node (lf 33539064504365) (lf 9127780360) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 130855037943876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195149)) (node (node (lf 26940786663461) (lf 1144037460319125600) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325151) (lf 15839158380) (lf 17114325151) (lf 17114325151)) (lf 1925227) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 3211649) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745419407) (lf 9150359766565317345310) (lf 11745419407) (lf 11745419407)) (node (lf 5839167571) (lf 78074720927756) (lf 5839167571) (lf 5839167571)) (lf 8121131061)) (node (node (lf 10268893331) (lf 878307492130979886) (lf 10268893331) (lf 10268893331)) (node (lf 1515671) (lf 1008905280094470196) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 8781641049076476379150) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1139548161054703836)) (node (node (lf 999903581552459926) (lf 126456924340326) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 95509714830349899919687724) (lf 9530433550) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8634112179769926238370) (lf 15972958318) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162395)) (node (node (lf 101716168319113) (lf 1143997876692451352) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 990882084149420068) (lf 581699) (lf 581699)) (lf 1941613) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p28730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16243a74f558d9e08627a7c05f1e9d3d4e0ee85b50bad3d4625284d69e9f018418a4f4d8bc218ea735ceb500ee0c947354f4b8dba137c2924e419c8207aa7a4ce2d0c213d1e021809e8eb71f343ad4089840e021e043801701113d1634987008833100c252804d08313d0e2fc827704293d0637485129e7f015c75a41c384020c520ddc1c3003606ea79ec48709fd05c60b883149e7713bc33c47b985ee1f543dc478190d61e02778c5fb1de13ce62ee85db0af21722740c403008e3a0279bc40308313cd63ab875f90d61d7a799c407089d3cc62b684749e5f123c26e4dad8806013420d4da99b521b846d64dc985a23722407c80f108e1f72796c4ed0a4d3cae00f80b89e531b4c38b4f278dd2184a792ce4f0c992aae5558aa10e4e2aba791c28306290d4e16883d706a53c861438dc69e3f0b441a94f1d850e17e410a4f1b8dc61ba46b94f198bfa19e278bc2411e2b063410c4f138bf2085a788c4850cf13c3e2fc8eae90a7214c3304f0d803e04f2785c02103793bf614385f91df93b361438ecc8eeb21ac3ba4f09819611da3f5c8650fd53c1e07a877790ba1dda3bfc77f10d21f5a782c4090bf6113a780c5fd1e013c0e02e80c501713c062fd86789dff0a1c76745f58bee17d433c4efd8436008405f4efb8676086a77cc403008e106a77bc0d501dd3bd6013844e9de70cec10c4ef18322086a777c3f914d93b460248ed09ddb102433c4eeb8bf23ba612087789dcf06341094ee5831a06e23e2c86b0f893b8e2b385129dc30cc41f84edf80423b0276ec01902753b6e226821a9db309047174ed780923b260c68ec89dab03047174ed390760e043e3c8470f8d1d9e3e687669da309040524eb18bf2086c7588216901721ac4054ecf8bf21932766c5f9043600a42274ecb8bf2113a764c24103713b1e14385f90ef13b0e201804b1d853b1607e87fe9d8716a420d4ec18bf2086a4e5cacf0136272a75fc02f01293af621d8ea89d771ab4354855882f305e41ee80be9d7306340154eb784fa02ea742c0950eba21a43bf81411d093ad601780789d670d2409c4785908e1e12758c18d04bd3abe0c6821a9d5b08fc755c18d03793aa675080949d4f1ba411881530c26375c04b4ea58ac22042751c2d505a600aa750cdd70c253a7e0f281a49d3b170c2174e7d850e02ea3d4c81b0f5120f601d8e7c8b73072c2dc4561903620f22aec561088a157274dc447089a156a727c6a907b2393a38bc6a90e2d3a661ca86cf0e013a5e023841c9d2b1afc350871f0c5e1c32749c2cf065a0baa748c0770ed31da443487548ff31fe42204e8f87a60fc23acc85d0eb13a363b5883790d620da1a0c2c9023e0d02745c2c9068121de43c88769d1313a40b581229d0f0c2c1fb4e8581aa048a741ce7b01291f6643587d89d03129420c4e7f9bb61d7273ec093081e39ee3b387cd0fc139e6187817a9cef1f9c42e876c9ceb1a8c2dc47bb90f21eea739c149189139c62c986789cdf127c33c4e6d87a20fda0c0c69f063e0602731c3dd0c951ffe34f867d1b9e1ad473187fe9cd707ac6f6c2f71bda1e52734c69705d9399e35486c90e251ff643887fc9ccb0b3c1ce83290d2e0baa731c87910bd397e193869f1cbd1e6e427879a90c721944314e618d261c0a177c2cf05dd397e0f886b51cbb1e6c42788669cb70b3c19482ea8f570c9c34f82c70cfe066c0c0c6b505ba1eac430417d82fa0c2c0c04e59828a321272bc6710dfd395634b87029ca70f4c1fb4e5187521492428c56f0a491df6432877c905f213c41747538ea6214433047ab90e21eaa727c6d50e2d1ebe3a987af05ed1e664328798905721e4415484d909e2132726c69b05d9392e35483dd0e2e1c6433a8279062939260dc85b29c8f0b4435486d50cf10ba616782e885db0b3c1764e458782390e361833f85920cfa720c82b10f21e5271fc8790ffd38f636487149c7717cc3bcc18d04291c1e0c581da8e0b211c3bc42e7859e0b9a1fcc7070cca1c121f4c3bd07d20bdc6f687ce87eb0fe417d83f49c732c545a1873f168d38de58c8b4b0e462d3271ac04b013d38ce1e987169c6312f42164e2f80920282716c8390fb721743ed4e2b86120fc225bc6a5096d38a6025841a885f10142174e2780960282712c24d01411e8e42787a29c4700e411080951c430a8c3af886b0f4d387e13b864a8e9f02543b0874f0fb6104270ec5131c371d8c70cc847101d385e1fe8589082138561fe858900821042709c5f3089d38462f6844e9c1f064433c4e0d8492187a705c7df0f23206c3c844f589ea19e2704c5ed0c3d381e1358dfc9c0b119423c4e0389f2113a6eac0391baa025604580949c0303346fd4dff80820794219805700f137f604680aa9bf708ec0504df984ea02ea6fbc021003637d610380829be70ccc1fb4df189661984400887110a51f8e43487e29bdf19543084ded90f21eba6f5c1fb010537a6014801b0835379e02d80aa9bcb080c0414de388c611e26f0c3df0d9237326efc75d1bbb21a43b44ddb90d21dfa6ecc78110d61daa6ebc83d10361d926eac1a91ba71d843c7c85d0f1d374623280ba85eb111c23b42f185e20bd41f34dcf88fe12ca6e6c6a90aa21c5a6e5c6ab03aa0c526e4c3d90daa0d4a6e3c471017d190e35486431b8b07642e441f7840a07dc18a45b98ae216e2358c69f0d61) (ReplayFast.packedGroup 6 0xbec0bf417182e605c2720c1cb1c8216e2820c34f06a21c5281fc5a1082d40f603683149feb17cc7fa503b8152377c04950398bc218b43084f67831a3d9a81bc5ed1c0540d60288076a067405c04950318bf2380a817c2150432074c816c3d5051540ae2b3850ea053170c2eb502784b60124052502584920292811ce7b1ed9408611080948aff06442bf485382d6214a80ad0151bcd407e1388214a03b116c0b580aca0370f3c1f84e7d88e239f280cc095202f39ec20850158ed61d7c04a50138be240462f78678a01f188422786dd09be1452806c69b05dd402e06a8141108140260dc81bd0b5a0baa803c42704c216d43254fe188663f82802c5f10bde3eea801cf3b0cf217c42275001850e086a40bc7b7102d3ffe201844e9ffb1a2c3814ffb891e12ec2464ff988b622027ecc3fd1fb13fde0ee80789feb08f430f4ff38bda3a227ebc45b1fad3fc601281bc9fdf17740dd86f71fdb0cbc1754e77884e39dc6f34feb89e213cc78f4fe98be608f410a4fe7843a02527f2c4fb0cf13f8e30e8f338dee1bc479d8f330cf13f861ff8fd89fbf167c2c98f3b0a52149c3788e6e9fbb1d7477f4fdb844237fc79a8ebe9fb3053c24c883c9faf05ac0544fd58be6187a7e9c2430c3d3f4612480a09f9f090c7d7c18d04063eba2f5c7f30bd53f362d08ef89f97377c6f34fc98be608f47d14fc78dba18727e2c75d013139c62cf8e709f87162c41387f09f83111c30f47b1905e1ec27bbc45d1eed3efe2c0861e9f7b13a43fc878902453eee25084a90cf13ee627381269f6f1f847dac76701253ece3ae80929f63109420787e30fad3ebe0228fad8b4606f27d5c5a30c3d3ea61ea8f1e9c1f04bc27d84fd1c1e08627d3c6950e053e963f187549f47168430f4fa18932103a7c8cf911f3d3df62c4803f1ef93e7e06a814502453e7636c835282130c54082810900553e6e6ee80a89f331e143b780a89f2f1b7430a4f958dc2196430b486b8b0621aa7c9cf6d0c0614527c8c77f1ed93e3e2e1842a9f1b106c79b84a10d32165433c4e0388da380a088c11100e93e2e1308dfc9f1300f40d680f50b02123c20e4f878dc219643094f85897a10aa3c0c0d509ce02347c282611bfa1dac3c080151dfa06147794f85842a085c0c2833b0e9a1e0c0934f839e2e1de4130833b1bfa37640934efb830a3bea7c0cdff1ed33da42084f7f8ed61e0406a81229efb18447168f6c9ef7137c09c4f798476389a7bbc0511c0d208e411882c9eeb09cc18a4f7389c21fe27b8c4e702493dbe21f85128b6316742d886789edb126420a4493892612c406b84829eaf172c3254eff829e025a77ec4e71d7303540934e9d805e024a74bc5f91d1311a42e1864a9d0b13a44294e6b80a202a2718c2291d7d373e1148870910301446fe45c588d601a405f41db862a17140ed48798ebe21c601b809490df080c042486b83121ec2434c26b1bcd21960b58841001202a242ec5e104d618ea42dc0510eba37746fe485980c6101475c485788e23bf242ac02f1cd520f6045883c8e9f00ec3a74853806e3a120c0c67f0301213e1fe8f569083023c74445b98d4616e2419c4671c6116ee35185ba8b7b1a8c2de440f87fa103a209c3fd082510561fe841488230ff4208434585920d1219ec2c9067912ce35284b2904b1a946e746b78d3e1ada359c69f0d651ad634f86b4896b1a9425a470f8d421c3a386c6a10e1910a61ff842886870b241a14129811e04a2093c08f024d0496047812488470ffc211442787fe109a091c08f024502b604680ac85bb0b1c16e40af811a02ba054c08d015110961ff84248127022c04940978116025a04cc08b0131207e2388efe8fab11a474e47c38faa1f0a3f9c8650fe51e36432878c8f9b219441247518f9a1d423e5c7cd0f951e4e3e687928f131f343c4477b8f9a1dea3b9c7cd0ee51ede43587b6802b21ac00a44eb903e13aa402c81f10091fb640f87ec8313213c0c44827909e209a3cfc84f0f3d208e4388852903721c4437481590e2208a3dec8710f791e76438879c8e9721e43a547a190f21e82403c81b11011f2640d87c88e9b21743a647e790ba1f9a3d9c8690f651d2643487488ff721a442047f790d22052330c85b0cc11fd642c86608fe7215433047f190ae19822f5c8330bd513ae40384ea89071fec24144418fea11023f7c7f308811ede3f884408f6b1fdc22047b38fde110217bc7b705ed1ec63da82f68f1b1ecc17b478b8f620bda0c4c78d03111d2e3c58188802b1d2c00a47518ea200523a6c74d00291d263a480149bcf115c0468de69d2b100c74b43c987923a5271ec6a91c7938ce3548e328857101421547138d521c4a38dc6a90e351c563548714891b101c24647198d521c6206fc2d501bd0bae16782ea9b8b1aac6e245c98d561722218c405086110b6202842c8aff10242bf44178806105a20ec4030839106e201841a9e0711947814e3b848638ea714c4031c51211e2478526908b18ec2a288451033211c40c4e8581163a127b5c2370ef13da63ec87569ecf08dc0de4f6583721a6c72d4f6383fa06f27b0c469089d3cee2788f3a9ebf177c10c4eb9808a3ae27aec4450a4d212640d88489eb716542d286789eb31c2c31d4eb788e23ada055c05b011a0ffc3ab876b0fca01dc03c80a90156109407d83c7039239aa7abc03b045e)) (q (ReplayFast.packedGroup 6 0x18ea8cdc45522bd3d9e0228f66a33311746fe519788be018c21751958426464e012813aa32301746e8518f808602828c6c4af0c6a16d4215518b827a009410951898dca0e028c3c76b0ebe436a8c2c1571e8d3e0e1208f82a30708fc3bc518180d21f528bfce1b012d45f612c85f322c545ee2d6859b0cf145e62c081ba908b02e405d816504c221128bbc1cb22eb15c42dd517387420fe277ac349042d0d3627e834d1de945c620380dd09f604dc227816508a202a28b3c45722cd3f0e1218f148bd317842f48fc2a2df168c12d8e08a00f016c6ee87e3200e37f289cc0cd1c4942ee2b691389e13010c065845f21763c228b6c043048a02828b5c03b081d45a62528416904715c42f288231ce9459e3f18ddd00b643cc05484af0ab545962b78474a2c706341a48218a2c3117c2b78476a2bf015c213515d8ad611da8adc2290129211e09f88469d7b08a475e5159881e203c28751578fbe158430751558b4618927dac5131f6a204a8a9c0dd091944068808098a2a3159428743ed87da07e4161514fa202025a412c0fd104940f6035903ca2830f7c09e50a182ae428219bc07f066e046a6cdcd9b07ca35426cdd1411b35453638586349dc30ae4770514b88c611d220ec04b0839452602b843300ed015602a87ae884b1154212514783fa06ea8a2c1eb162f397435a4b0d961a2c5c2068b08a2870acc10a514187ca350a7b0c4051ec144fe06683f4a27b01a4235842c9f1f11a47c7513b86660fca77acef5027544e62308476a26f0adc1fa5135895e115c879513382d639aa898c14d012544be12080a0a247053465bc22b0131265e4cb8999081a2672650c15b01492b0606a80372246049a559ccb71941040e0818acf157a0d5c564410382062b041b08ab482070d741b68ab281ff040c07f802aa25b00ec04a4e9180a23a446fe4cb7845232da432cddb1bba116c4324e0b8822382c0d6512b8b263cea894c05100b630ea819c03b2065449e083802aa24b063402281bea2471e143b180989b0f1aac35486509b071a741764cb7996e366c1158d82996f08941108d869943328465b821f194944861ed83d71d8142fe35f90bf0dda206c43d511f894e3cea88ec05b08ae02ba650c2290446089c650511b8f7621b288cc03b1d06103a88bc6ab0d52191a634c05b00a231a288ac05100f1444e22680a500360862888c06b085d21e643c87a68e9f0ff43a7510f81aa442a886c2a5210a379a885d01d2213376442051078eba02527cdc0511f361d72882c2290caa184a2adc1650ab5440e0a790db2203386c28850ff80b6109a87ec44d0266086a87dc0810106074c82350f988ca11da87bc70b0a8943d60ad825101453a867508098a1e7016c21250f18dd214527cfc4e71f3d43be12490ed8be60862875c80f0a2943a63e58812a1cf1e2440950e5881e438e4078510a1c300bc028888101523ad403b83c701f20a3c0e48854a1bf04ec86ec0250431436e01b814f0125436602b8424a1af052486ac03b01253e4e1fe803b0932053c049875d0ec21d8c3d987db1c323e4a106c017003e13cc0ab844f0276083405250d3869204ea868c085099610b20f7c1cb03dd433e0398e5ea19b1534719411581f20452365c6cb0d9a113a865c01700420702864c0630fa9431e2fc8f6aa18b1b2437f467f8cfe1ad2745c6c71d15430e341850d0dd943061cd83f2a17f1afc38650bd9ab21b846ae50bb80c610b42648080a1731a5c3678f1f05f60f5471d82e8a16f1c8c85ac3bf07cd42ce0958352a16317b431050af8d921c5a83fc0cd01453b8e00b842e9c8313847714e17811a05ac274907f01511e763b0875f0fb6385c72084108f2f07ac119879d0f2d11b6276846d089d42b601c90ab845e0252278c237031a113427984f10ef208641398f1ea153149c29684df0dba429e3d988350c2538960248e249d373a6c2ac83df0e29429616580149c83015c3ab87e500ee01e421383251c8137c602b84e11be11eb63cd87aca13f07ac84f858aa147113430f50a189e6149a84fc8150f2d42762268526a137127c2539012a1331b7429450979f361d5284ac4412127386428750918d4e1752808c6250c3e1b2c808508f8e9a1d82846c5a11c111e4e3c9883ea11720dc3085089805e1844843cdd701293ef606a8fbca10b37743d2508389f2060a840c5ed0c9941fe3b987f8a0cf1a6c83350018bf2400283ec00b00f13da621980351ed141ee3678f1ea0ef088c83b50798b4238a283bc5e120e2412283ace0b035105de0bb80b89ed337fc2c48f68a0e71f64208505189ee4142838c5610f6941be27b844ea0db01042c48414a0d7016c22b80a8a0d312fc2164df189ca138c01a8433084a01dc07d840f0822109421384970ae237c2833c1b505d1419613580aca0c7018c41940c980860322703c45d1c0d41860ab809ea0bf14a429386950d9619e282ec06910671014419505b891e103a1ecc6d507b21c527d0c03f1f41416612a80a0a0af17f47dd505589fa13ec2ccc5990b5619e2829ce19088141462fe844ea09f18e4826c8490ee137ee2d481be81cb03940d540c9819237ea825c04b094a3cda824c5891bdf17846f740c380ba030a823c119022e0c52822c4590f651dee3bd88129e47103449b4df984fe3c8a061c0c31bf1410e3ab875f1d3919863e1866082e7) (ReplayFast.packedGroup 6 0x45f47838bfe9f5308647d482149e9307047a48622a3fb0df41f28beca1bb17cc86e51f3804a04d2609cf07182530862f9862296b31c2c55f4205840a0dfc5ac8b850be6187c2c08c210b462e0a8f7c4bb0cf147a600e80290371478616f81baa2db1a6c1745091893e14aa15fc6ab212108162f98275042a008406380b7057a0afc1e8820522da0fca8efcb951cfe2f327acc4591eb1030e23280c2a3ab168c5ff516d8be609d43108217071a0afa83ac04120e9385e22d8e169c1f11347074f91807e3e42868c06321a1214e274885295830504560449387fe124a42ec65510b93a9e0458ea69d3f00cc74f50f388ae43ca8b5c73123e5430619490c09f57093c7d54189859606223a5c2cb0e95120e20084829edb00fc7b64ecd88e23b320c0c2c70301458e1239236a263033c6f150ff877e47a285cc45721fd40861e291de9f8708fc8b14faf819645b27a4c391217119fe18f867e9d170f147454efd828a3bf26c1cf49082105e6237817898470e6c8ea4c1b873a47ba608c5f31f8530360258f368aff17ec2bf4bfd865a360a5b3c4470c410dfe1bf824716b317cc8e88b58825337640944b658076493a5accf0717990dfe60d8b6524c200ec1fe808d059a0b2c606837f20420874121809516ce1d74202874900a22d6427991fc97eb0bac0dd437f981a17cc8988b6500762fd410e8243012a1d943c887c924ba08746088bfd22d6160416482c706fe18725facfaf181a17cc8988b6500762fd404a87650f221f2492e8bf505920b1c6088bfd22d61604311837f8dba308c1f2837e97eb08941158bf4983744c45b28f0700760ff404682cd0596304c11280950eba1d2402d8c1aa2e3018c6f54b6780760ff404682cd05962d9c5fe805104564782898c23d2041435e22f925aa04330345b285f30c3e3eac2c08c2124ba2ff2610c03b0456493404a4c1ba4ba3082606cc0d16c930661e7913a981b0ff401d808d059a0b2c02d87490eba44c25b2cb65181a306401d83fd011a0b34165874918361d747f34c1980b6306260dc03b07fa023416682cb0e92435c3ae8be5204238245fbc5a317ed2d962f98f07183649845cf8b5500760ff404682cd058a0b2c11e861f0c421a4c2c986f10cf2499c5b280510e9a423c3b6813f22e1499e78392651835306692e8c18a4cb15bc931c0cf08f9051e0a38bb6a4c30ff40468141211e435402d80510eba21945ad8bd520c62f1292fc14d176d497678392591799496e0678478a4b3117c8b25257879e0a2a92ac5f324a71bf431152518caa18e2927d021044249363b2879122d5492e10180868a8713842a14df7819e37da924c40523f9435e04682cd0596435a86ec34921ba04d2923c56721ed435e3a6876d1c0d3ee60a48fb89beb033c6fa4deb808a37aa73fc14921ae39fc7dc524584ee3bd27dcc2cd05923ee2847c2cd059600ec84790d49cc7398c3234f0780760b3416390db09323c1a811c03b2046436a8b5c2cb058e00e40d54f07829e3c1c3b04847a2d6211c86a524387fa20f2920c49920d948fe24c80f4a47b012c0524e9f85960b1c74f50498446412291dc4f302b214aa91cc239068e09cc10952378be60d1c10b4f03818a3c0a91ac8130ece436a6f5c0cf1bd548ce2b290f8a46311848b2522f84d6388a916ce7b1dfd48ae333868d0b92175a914d0470109489e0238df4a44b117c21652238492463a7a3c0cb1e8d488622d82611101416e82d8f5c8a331464227521f8bba3fb63488feca43b374405e82bd057e01941e881f6a437093c2f98faaa433113c776c4071dd9485e22f8478a42b401c3aa521388063b2a82bc403089e3c1482b4e1f8bf2387a908c5a91b59483e261842aa41b130c216520b87fe138422987b2a413160420b520789c21452902c48f2205480e2d0841aa40317cc10a51ff894a40fa8fec45f1c253e760998f9ca0eb41d420851fb847641fa879c43321e547e622d80a8a08b138482251918442026287dc0cb21753c0e02e8f0321f64642327c0d52395192632784470c9119163208645089d431e13b90c68ddb1b0c37651f7864e1aca35bc3270d6d47d603981f0a3e719ec35951f1839207aa8f7c32923db1a5c17451eb87ba1c628f4c7230d7e1c3a7cdcf9b1d39479e0759102a3cb1acc37691e3903621828cec45d233942ae01d90ab1cf641b26e9cdd3035547868478094a3bf1b1c3875043805e01448218078a3bb0cac34d81b305d9476e1e883f2a3b30cbc34882e8a00f115c80351d78f8e1d8a8eac69d1cb5474e3ac8074a3a31bf431051cf8fb61fba445c88b00553a3e19a8e8ea1f70f6c87d518f8196463a8e6c7731039472e0b588411bb244728e4c39f07e9471e0569085a10a0a923a2c3e50dca1d120ffc04505be07fc0dc51c585460c8415251c3848a32828e0c15b234546fe0ab80a4a37b00e481051bb89e6434a8dcc6fb0cf13ace27981591d6546de2b790f89bf30c546fc8347042546d60f28221055146ce1a4813480ab014c02a51b185be08040dc51af9eee09ac8d5513388b644ca8d6c4bd1f1d46ae84282a2a34701248d151a9848a02928d3c0c11db146960248257014146862b791a0a347095c052518987ca46228d0c0c121f10b9e19682e68ca317e43284f8588ce3e128ced19d1bf9467e225802aa12f425c03b4f0b802e3c2a8cec7711092))) (q (q (ReplayFast.packedGroup 6 0x18149588be921c23f6422891651ae14ac63b2884900ee11749584e91a43a431c0fe8e911fb205046b88d191f864b5622391649d2304fc90e818d043a3a44130926105763dac10991df089a0e346094e9188ba00ec4408e910ed64ae63ec92d494ab07f4118821d19be3f6467292b920661604304860d037629541d48b30a573063491c8b7d170204fc0a08cd724c20d2427982710276006406c91b10629487610e884f17522eb495c8cdb018e119413a921ca573213c5d58ba7051a00ec7ec8d2f0ade45948a58451088a34d4870807725713b3e13b8ece86a70d4c7a15305909e313a981c14119ad4c062da8f8486a709f4760881f04721b541a952ff85a20b4c10d52fd8dc64b220fcc24b03f145161939144a5f709d415e4e7b9dfe39ec7b652f98bc23a82843d0870c2d4bde22d87b2a5cb116497252f58dc24b22979c7671d7d4bc62e187d508d23e3c81485db0976169c35d85f51cc640f2977c7dd0e0a03da976c44125d7386428a52e99e1620ca973c26124c14b9637085e101160ff42b384e1208a425441a840d25b14b8e33986fea5c31bd437d8f3b0cf2127c25d8f5d091a007c21652df8b8215fa7b3c1fb1ecd4b76130911ca5b7035409352d98bc2194c30752d78dc6185a84bc051212d43863ab876b21c14b56074840ea5a7111423c52d1846e0af2967c23704311e7601d879ca597194c2f092caa59b16249378e14a5971b8c75452c98ca649d2935c65324d51e7622b879ca58f3afc79a9034a58b01dc75f52c38b024062960cddb1f3d09b62f0908880ef1174028875d0ec237743ac80a91bfa09b403b50878076421a95fce7f02794af642a86930bb921562ee85db0af216ca136c0f9078e09b442a4e1f88d2170c70f52bb8ebe4ae63ec8846a56f110c23d52b58b2e19e2959c5251cdf129c73752b18d421a8c31a52af89e6056429452ad80ba03146f24f1984363bc478c52ab84063ab2954cdc910ad3f160a092951f894a9e8bb90ff0c6d3c3627c8f0ca1e3126427090f09d43053c3708ea08e9710cc79f40e381c601da2c5c0570076022c1fe814101aa40cc049883d0d0e1d743f18749233607342ba874b1042162a952c2db157d4a8e6f792a1907e1d9c8ad529f89e604f2710ce2122b513ae06b80d509d54a762fc864aa53717f410a529986520c5294bc5810e9d37960228de49f23139c7c8529588b22d4a949c45920ed3a662538e98a52319542f08fa11c5a3c9a947c6bb0bb5439e94490e71f3d4a367528616a5174a2c7d04543895e05942a1528b8fba3864944c4e70932051428852878fae3e82758c2270dd2185a289c6dd091e14b20a5c6e90296144a235c46b085d17a66e48eb08bcf179c2f45285847e37221dbc3b704160ec2941c69b05d54a0635384daa4ff178482241278676049a93ec5e108aa1eca83ec5e108aa1eda83ac0351c2a162411181e50fc241d43ad907ca4f7089c37490a68e330f4c38c47cb8f960e12275c4eb0fe949e625c8678a4ef20cc6bb45ad88e20a1c40f85ad017d3b4e1f28ed2a4eb17843094eab8092090475540e381c61d22939c5a70be90b7e0c6823f05be0702328c4710d521aac14386509b07178432a8d82a4e30e940df486f808a21ba937c7df0ac2185a7dec08f1f79397672e86b29b0701042c482231b0504c605d8443088e11bc015821b016e0414098526d847e3b1a935c5e11b053c9e1138f269e5711bc0ba8f2b027949a63498e570b65429e2f08655214d3b4e11386590dc63b4c30947cb8f9620fa83bc3fd20ed49860c69260838707d40e15267808216248248793035149861a4925f847e084a92ec4990a21493e2b086149dbb09141a4815522263b74052524d8f7a1e2a916c70b163947f60ab84f302712d4e0478b5287af1624111861082630f5c098817ea3c3447c29386fb1e75447e294911f0a59477e0a0814f1a253fc600c8ff09fef013c7fb8f0aa3af386c04c417780ca05da8eac4e70292144a786c1751e1a371a871c44d0c413c1e0a7814d1a992fde24c90e31f412e7e7d0877f1f3d2e3e62c922d1f412dee12991d096cb11342924b5389d21eca0fcc1f923c10ed616782d10769166e16a82d102750dfe23e84d3010d051e0a3821d00762d9404a87650f920dfc5a982c9058e091c5c2814d0b360df25a9c14716a62d960a3823d175d2d562f9861c96a72d4c1218ba696a7051c10e803b249a02522d6c1650e1215122cdc3e5171d051e1bf814716f50b1604c91d706f908163fb8540828f0b24163803b0b3616b40a3925f01261d943e482c50b022d945fb41478b5a2d4c2cd846505920b1c01d814701261d943e48205058b08948fe42058076024c3ae8ddb059a0b141648b550be6188c37886f71dda113c26f84f3024e2e7a0a3c2050b362d4c1fa85ad08ca051c5ca8bb717da13cc11283e511d6384a5a9c59b179a16b45a9803b01261d943e482c9176e08948c48bec97ff137c3848165173b15b42af4b5382a62eda2d6c205175d166e232820517fe2e745d7858116ca2e9c2cd85ad058a2d4c79d8c111c260d2c203917a982715bc2944b9d97fe16041028c1316ca2e747838bffa4aa477c5ff91d5044246f4926c7650f223a7c5ad9237818a38128ead255040a304a7f2c69b1d2539fe27e8fe4973b2e7473f91d4973b168c5ce4f078b0208146098b6517ff) (ReplayFast.packedGroup 6 0xcfa2a5c54f0a96113a083c1490125037e245810701bd47e602891f8a6670f4c998c3cd0db537ee02681fd1bf511ae034846aa65f170c2ed532d83ca388a995c5df25fd4ca616982d120014c9e32185daa64b168430e53238a3a058a876c24705a60b44876531f84824c7a990c15521054c7e182830305a60b441098219263b17e414550ef85a60b44877531b887e145294fc2d105aa4a7a76dcedb027906ae01e81aaa633389c71a825102c109de16982d104ed420e181830705a20b5409a90830b354c5e16982d1047a43b21f6c23707d937ee16982cf1bf50fb60fd83eca62304fc0a78141179e4c445cb531582ae4c42795c4f91e553a8e02e8ea2a6270974052531189e6166a1dac15b0dfa09741da50038b3e400a92ac2fd06120fca8aad0450eb944ae34d86788d0f08e4343505b897615a2171c2e30b4e06ea7f7c59f22553a6e2fe8e9a8ad3037482d44b9888e15a425c8e9a8def1bdc3b0424f83fa093c2d1915524aa3fba987c6dd0a2d4c3681f90051f450ebe1a483ae84eb09d411c834904254c2e19d8382a6131b8496c530784723bd2982c25102aa41fa97dc32703d51a1e27981590d0d4b7634b82ee903b1d9c40e47938f261842751c403008e3a8a65bc039196d4b463c4881ca58f011c78152c391ce06844794d85846208bc6c241ab85b606aa6e9c14d05b6374c04c52af8e1215620bbc46f02ed486613a8fe887db01141f646f78fb61052378c4cf010d186637886f70c324862912cbdf17c60c528b6d16d23da18928dcce4d075d465637e92ae8deb1bd48dc42c3827a04dc1c583930585464e11c821486db0db451950e1a3263392839d08302753d960fd8045031a3d947b3505b893e1232748cd5102a635ba0cbc0632449065601d8197032a081c067921724b6378c23e80870f2e0874961883d89a617723cbc2bd1f82164c2698dc50bb515d606e813a832b416c3cb8fd918b23f640cb805f00760ff4045828d00a215d441e8e910b02168c20887e10eb6445481a80e10ea206546974e919fea065a3cbc197007641cc82d81970f2e3fd42c090331d220aea3cbc21d00be00ec1fe808b051a014441e814d21c2160420887e10eb6445481a811301c21d440ca81c70f2d43867e09164a0b7065c82d8fd919c9416e7488ff50b02416c819483d80760ff441e505b829a337a0cbc19700be3f64821c0cf08fa15bc6b74687869246520cbc05f18ba410c02f803b07fa022c146805120b64b1c75f91190eba1d843ac87db00f210441928687032d416e02f803b07fa0a347ec8bdd17c235bc2b79165107a114401d813f21c2416a821c05f19d115d601d809522321d843ed84110d0e1d643ae83fd01164b1c0289115064a065e07181970ae920f6819883d01261d843ac875d0d0e022c0289043206a038c0cf92d0a1c3014401d83fd01161f843ec875b21c240d488a819501c21d42968c1130ae94b160b292dca57b3d547d452b188be11d294cc087252f11f491cce73243b01842698f38a3af08f431051bb84a6189437c9010a327054c66f51798076054c8eb90f78dca3902839c0950ec21f6c839509f889a14aa2bac1c70aea427a85cc4611e6101de27080769e5b15ac796507388223fde2c08ff49f4b41cc8704e918be62dea60ccfa522bd2e3e22e84e902d643da03bc70b0a81017e02f8077040e033c23e8087171e087426992970bb92e3e15e8c19058509e613c8b8e80bf01dc067805f047226ca739c6ab0d4e176a1f6c2cf05a606e202fc21d00ee39cc0fd8045019e37dc6fa82c307da11f404381b900c2017c1f582cf062a134c35585da9ce701dc06785ff0816081c043847d17ea134c95e4bf5939e182c4e84b8f84f60c52302c38d042d01de5fa8077018e07f413a92d0898305648dd41f99bce18b485c407783f201da218c56f229501de5fa81fd007608dc03b80990ec21f6c20885811e16130203bc077171e2fd411b80770c0a0aee0a68c5283f307e4218821d17ea07f415d823100ee02440c682131ce640cc2c086090c1a06ec1c38e6502c629b2739cc5318b24984739443180ee2fd410e82310861304e1c383f2886307f415d8c53031a084c302838722f240ca0fcc26100ee3114138827300ee2fd48638c5f08ba17840fe821d0462314c5ae8b6100763f6462c8605012640cc3b2875d0b0218244248ddd03f23c2c31c8de7062a16d462b84bf086118165ae8b61027e050462486051f8613cc1a485a70b2e17f409d80dd0cf12fd603b930495a7013c568c45f085d211e1a48ef5042611348c9479d881215f422740778f3a01dc01d80950ec21d643a78581046e3fdc260c58103fa08dc0dd82cf031a431c15f85d70bba2b44348832f0c0e2fd456992391cca0e4415d821904e2111c2fd85fd062a371433c84c108591e7601d8077012a1d843ac874f0b02213c3ce80c708ca09d46e880bd009e019c0328eb503ba0b041e8884694ab0b3c94c4847857e2ea418a83350bb91e7603b879c84ef09dc760479d909e00ec04a828d00762e9c5d58cdb258a34d43ce8e1f1a59181627981fd03763fc409d8391182513c623280c708f101de10e921d00ee031c0fe92fa80ef213c118921d051a00ec8638a550c0a3a446a98bb717763c1c22e807709e243843ec856f108d1816028884f051a00ec04583fd211e024c819875f0c12)) (q (ReplayFast.packedGroup 6 0x46c4d3839d07360e6432f86ed14ba3a540a789a3133a265c3068d5c8ddb26f44c9850d136902de1e883cf016d197e03f89c3134e0e641c3839d06aa0cb432f89e5045208bc08d8d3f1ece34ba32fc9bb136e26f43768731137112764338861104e1ff42c7865f093927964e18a5d1add27363618341223628b24d6c433139901fe4d68691134e0cb4176804513ca01fc75649e58d22269c1cc89a9865a26a417649d986120fda376c9bd13761bb434086b190e6218c35849d795620764572453f80e2046a285c9d9031e075c1094509945214244eb8ae28a1314342858ad88a0f142429f850b0a0e285a284ca9d1542142450f49d9831e467c10c453f8a7e28624ebc50915b91bb64de89b1137619ec37649c7938e17724e9c9e513b210344e949d193ae278c20689d09387269c1cc89c309a60e1c1ce839b099e427c4d68ba5184217625d2c32d040e2e92610c1d9042d2ff61e8938101860fda5d2c3f7079e085a4e3cdcb0ba527169c283f69387269c1cd839d0a5a2ff41cd839d070e14a40f9c44d1e29062e0f9818a935705ac87349a984063c2c6f245358d4e1ab429a8ba5185626a44d549ad865a046a4d4c9a9135a047c4cd8733134526b64e38733138526a64d48733135926ae4d089c5023e26aa54dc44b0c4529764d3839d073230821a0c3c3068128b61b386ec8d6f218c35b4999933219f44d040b780ba02da505c67d0d0629c24eeca711416287c52e8a2d14b1276e012821a935f13cc29249a793b60fd229fca9b0a1a2a8229ac53f13ba26bc29a89a693bb14dc29c89dca74b0f440bf5073879e075c52a4f659cba1cc438e8a6e962f1ccc5364a658e6229920c5c18b0379277e0e492fb064e19f458b49db85ce3a4c34889db065a0adc7b2811a93b707f42ee85db036a076415e453f93be276c29f89a89b6b36d46d48d509b6b1b943718db49cbb29b4538872514e92996538873d14c9299e1e88a6695471aa41e98a5483d30c9c72e81e883b30f3c35581d914a9299e503817a94bf3a5408d4a5b8e3a2a8a503d073026904c60c78067026128165028a0714b614fc5334a078a7214dc52f4a05940e281429a8a0c945b03f419387fe945328b451985071451390e3de8e428c8311342b1864126954e8e9ae9102a74335549cfc6e11c814e761248d508ab702346ee87b30152137c2ad539b9cc642ba9ccc4f3270d405e01a90171d7d39de02d84571ced4e5e36887128def162437b53958932440a9c9c1d305154e4634e81c09c2311c4708538f9c9e0f7c0be81831e52041409d538d8a460e8c1fc531d8be6085a0d6cdc9042608641ee931c834f00cc03a4005835a00140d3538ba5d620ea543c6650ce216ca540ca85150218bc54353898aa205fa9c3c40508be113a63cc42118f14e1618482fb041137668058dd922654e0e00b8f36a0df011c79b504788c211d2734c46522c906be19581af1cd13e4e0a88edd1aa9371e04584e108b63e4a37bc22f0ded2af6012813c86f3021c0418061208d0dd6201906f1f190dce1448dc686df13f427d8f5a86d70dac1b7837b06ea2bea1b7c36b159e0de455a436b86de0dcc1b58abca3db0cac8f6538187a2060a9bfc3c31c854df60d791d895ef0ddc1b28af6a6f7119423a505b86a23c6257cc35906e20da457c4e37a35638dc82d8b1c80c7011c0318084a3571c248d5537988c611ea86ec24721b9124e270849290bb117442e521388c6484a2a7c3c50a9d15a6277856885c708041714ea39d464b1a967c18d259d49162fc9244a2d70c9c8b54781828a1e02055c4570155211622c88449047161c411505f889a417a9bbc6d1089d01de22c8076a6eb033c85d537381aa051488551d388be4d926eac1e5005e46f46ea87610016474a9b8c6d90cf139de326864704c216d473b52518bc21164928527d87fe49f29b7c03303ca01e2801c59320054db612486229f3b11c47ce50718bc241c46f7536b84b6187a9b4c0cb1bc54d9e3238e631e514d9606084789be3032c23c45e78482463a24bc3ff006a10cc20784111bfe37c424884970bce1fe29b1c4c3227944162f09104a6c33be402385811e6e1854247931a9f9709ac7e5528f888e1872158c433200d09e63ea85c31d1201ac158928f04f14d7e2508f36a6bb123c20b535b8096380297cc22f0ca64be27cece7d0bf20a1c0108023089e02f47ce8ec0a0cb11748325359818e37429abc0cb2309491611c92449e2b08fc78a4cb399a632cc32a8cd4a6ab12640a7914e9c3b053c70e8efe996f054c65b5353807202529a8cfcb1dfd4d3e1cf934d87160862938d27103794d2e1ee8714a693006400f8082a68f0f5410c5345a0b638dc5a8d05b16a146ae9a28e3720b646aa9a2c7250e5a1c7c58f4b518e722d4282dc73f0e52416a8d5c7250e3a2c6a82dc735169d2b365668ae90e462baa37bc03b0dee02627dbc03b1f6e10522bed1ab1bf90836202815709e615bc82d844f041a417c2be842ea68705ac7cf8dd920d546de06291b6a1e305448785341849242c299fc03101c54cf66ee8e06820f00ec1fe808b09ce1ecc3ae8106a677178432a8f26a2bb11848ae5339819a378a99bc02f01313dbe0aa91a2968f025c3b287630ac238647b78614962b2c5499b8b110e5a2d1a99bc72b0e862c8258ac73f0e7a1c9458a533581760f6c05c454f8d8e) (ReplayFast.packedGroup 6 0xcb44d381e903e507b620384030a5212b20f4c387073207b2061c0c314c6299453040c3818629c439b8a6a80f70cb44d381f307320e1c0f6807a81871cf458b407b83e601f40db870d033a01ec16780c3079e135435683788187269c0f981930e1a01c40ce807b07320e6c1ce81e8816f030c05b83f683d326544c889a3133226844cd8993051e072439981e883e70cb4726807c833b01f48ee819c83b305045cd419d83b20cb44d3838700fa39340f9832d134e0e6c1cc807d1c9a046c7a3819d132e0e1c09d934903db0d0477341d9934e0e1c1cd832d00fa3934267839d213e3c520e2c4030c4216ca0cec19d038a269c1cd807b065a0d044d041c580f6269c1cd81ed099e0e1c1ce83550466071450f8a1314361cc435889b4838b269c1ce839b00f6133c119832d033a07b41c38355038a292c53682351eca29d48fb81d910bd08d61e783f7099214b4725852f13b907164d3839d073601ec267832d079e0fdc1cc838706aa07141388aa2838b08cc7b291f7104e218440d89b514de0f14721419d934e0e6c0ce8a11134e0e741cd8a41070e28dc361807b147e19ec1aa832d0a0e217c3dd81c5051a0fdc1dc833e838b269c1cd807b147e0e74520867b065a14fc1ce839b148207140e58aa31476290c355871d14aa0fac6a3419d83da133c03d89a707320e6c1c3839d065a0672119ca0b0cf629620cec19d07ee0f4c1198a6b14363d941478d4684670a4c6a38f651cba1c7c539419d86aa0a341f583c9033a29c45258a59143e282c0e4823310be141a119c3c10f761e84383854f04de1af415e8a74833b182c1e18a57117622e45248a1d14161b0c1e08e4503921f043e187a30f3e21d41378233046a1bbc3188629033a14143d98fb287871cc41e18a131c8a446c4da43c3878645aa1e4ca6b14da286c3638507078719ec42f886710c21eec426881b1c8a291c398860b104e1bac32d86bd057b189c38a41ed80f6269c1cc839b070e0e7419681ed146228cc5128a0f0d3e0c9c4c98341144228bc4d482bd10bd0d061e782b307ed0af643b82c907920f040e48a350f5e13242968a2b01fa280a0f6c9a707320e740f68ae903da01ec4d3839915ce07b44d38399070e2b1415e81ed134e0e6454686c30d06269c1aa83c306821efc4318507864e1ad21e1c9a707320d541e187fd15d50f0e4d38399065a14b453e42bd899e01ec4d38399070e0d545458adb15860c9c36183c315be1c7415e8507028a3a2a283c6b70f7d0f0e26789a7070e0e6456182c900f62b6c34f8355065a2a8c264852d038a2b5c53d83c3068203f492642bd899e269c1c38399158601ec56d867b145a1adc43941ed899e01ec4d3839907360e1c1aa832d0d660af40f68a8b15b62b0c8b5867b0e62478c51641ed865a269c1aa838707360e6403d84cf0d660af403e86830a0e0f4c55183f7038a0a3429681ed0e6218bc8b5832710ce1e6c0f581931c9918be54489cd14ed07b62838aa3038a01ec03e89a707320e1c1aa832d151e2b1c3618a7f06821efc3cc8e4d0236064c03881ec8a5b15445fe811a8a0f1a0c03d89a707320e1c1aa8507158e2bbc38f83c5217e18bc31589d68a0f1cc4283887310da218c3dd887722d62a4c54486bf0a5a0d0453b46b3899e01ec4d38399070e0e745488aed15ba2b24193867d136e2bc439286ed10be1aca4dbc9a7073a133c1cc8add00f62bb433e832d07a62a8c1fb81c5051a14fe29f8e5e857b14345458adb158645ac39886c310be1eec43b834114f60f441fb852d15be1544725938f018e0af2386d1dd00f91bb63dd88770dd91b1e33e867b1675076636383c50f7621dc383870d148218ac0ec8a68936b1b0c30586eb141619ec52b49a9946245ac5194827944a291c5258a4d148a292430586bf14161ac4375470787820cfa376c9a7073a0d541e286c706823a2c810870d023a14bc9d28a81150a07643158a828a5b3a2c810811d0a5e4e92283c683104d132e05280d080f701f44d3839907360cb472681b7014a0cb44d3807d1c9a477426884d30996046c376807b0e0e0e6c1ce852d0a0e394c72683f707a216a42ae899d140a356a283c07d23ba0cb472681b7023626a44d384d109a61bb4062807b0e0e0e641cd8387073a043c16b914b0a0d26a622f90d08a0f14b42c089a90a0e00fc2848cad136e1dac4da87751dee3222284c03f1eda126497745078a5a265c29689b5191e14b44db85090a0e0a3c63f8de7192926de6628c8110d233324dac3fd0b021dac3ec8f6d198a3204666808d0b46332c1fb907d07a23dea4d4c581007626d40a789a91a7e1dac3af915b182235ba4dad0d50eba1d846ee87db1eda26a66728d3f1ae221a46b147078d4e0fac1598a550b961c1a4cec65f1925265e8ef8e59192d1bb60db91dd0d4e0e641c3808320e63b9a27ac6d309e90cde6438145197501fe5fa89b280fb0cb408d89a7073201fc03e869d1351062e022818a813b012404e407f934e0e6c1cc807d065a046c19b89c300fe325c196807d0236269c1cd8399066e297c376807f073a265c4e88c92932f1b8464f46ed80fa01fc52e89a707320e6c196811b19360cde021809c80fb0cb408d807d066e269c37686911d5a0bb2413ca2d21861afc56547fd8d06143436183270e3a479232fc14f1ab101fe03f865f0ddb0cdc2ee465f865a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c1ae8f0319ad0d762438c851df216040db8d11016e342c135865510d21dac3b888370f523ebc065918f0c2e0a9468689bf04160d744e041b7890e32140db8f09189106de2438c851c52303405b8d0b006607940db8d190caa474c8d78cd6898702dc685804f00d208d466b41b78b2a160434c8403016e342c5cd8b97230206dc2348cd7089e445479d87571a2620dc28c4487898634642438c491d7e1d8c70c84630a9e452a261c0b71a16121c6248ebf0eba1d942b0808b209237bc68785811bba02dc6858f7719ae2e6c5cb8465082e130c688927d09be415a261c465227a130c23a4487807202dc68585091a32121c687858908c6459468980950eca158428ccf951a35121e2848d192192344401c8b9b172e100c0238f3708364b1c2318cd7012a1d742fc8ecb1bba121c6f38f5b04c21b4c3264509807214246878047016e342c20d85812545142601c80b71a164a84824426d85ae142205bc521189202dc687826d173644c406782070aa6489a05bc5191a1202dc68b857d190a08bc2908c490b1249942fb457d8a420324624452184da344428c8d09016e345c2908d0f0866017c70a8c850fae033499c827708fa13c468c846119ae178468a808d241615bc689452184da344402b83ff0a32342405b8d1709e2335c04684570afa118c2308d191a2a17842908c85045e18bc3b2875d0ac237743f1927d208a2204835853b1a2610a48b48581207114860668c0d1c4e38d4290847c8c5f08bc75f457d8a32342405b8d1704ee321411793530ec6386423a854f9a3645942b68d1323be4e7c68a452184a214840b0426d88be15f413b8c85242e033c62484750a9e346413685810836105c314c017241909b628c8d09016e345c117826c8afb15f486b8c488bef39ec689457d8a32342405b8d1708be09dc642822f1a1e16242a78d1904db09b43298d1a8a9f15f468790c926724604624854f190915f622f840517362e5c2e181b71f1e191c731864b0af7067432245198a32431c68c4519a272321405b8d171736189c0fe92111a1e017c28c8d11086631240678deb0aa7021c90e847c8a33346c05b8d17227232149088d0f00be117c8b28d1325ca42e468a40b7816e3124067857b08be1464103847d010e08f43cb40b78aa6342405b857c8aa715ec2238faa816f15ec22f8d110866119466b84611a2a154c64280cd04aa028c09f85f71a263e8424c84e10fba386405b45f78af609545b380cd20b2006c051844702b64af22bdc57b08f115f67e48d0e8af73f2468780cd190a3fd42c091652046344a28cc46308ea378c0678c49019a321427885190a9e343a28cc5ed08c6100c7d185a1264a094c20b86cb0a323e9a2aec057242a01e22a7c1950866153a2a9c0710122029c0ca8d0b01a23f6c90b8d108a9f387c688453f8de619e229ac08d25ed14b61e6838d07e504e61f991db079a04e2084c3db02110cbe348832f05d9143608591268a0f0e5c83d447ba72e399c31040b78a2a144436e8565016d10ee00c813686ff160403d433f88660652169c43322bd09de066847880ff01fc5d8830506060be41839317244901fe13b8bb1019a0dfc90b82d3176209dc066866b0bfe19d423e856f0dfe08ec03f4277976209dc02f8b6a84ef0dfc13b82d388762d7213bcb6b21724964045827707fa11ec3ed8bcf17ae1384169833f0fdd11ee92c827717620b3c23d8c250a0e451c9208c048a0f16047b6447ba4b211ec2c08f6d179d11ee92c827717620b3c8a3803b01160ff45e78ba909c21624117906d05a60cfc3fc87b30ece20d404c850d0c290cfe22d845916fa46045f342d385a60b447af427797620b5433b866b0bfe09dc11b85b284ef2ec411b821d176211ec06382b5055a0cfc18286770bae09dc2e4433f88be40a48b28b6b007602543b285612656141c19f8b8c8a0f141c2c48ba88a0f00ec04a87650ac21d9c04583fd00f618543088507184e194c61445078dc2141461684858bc211743fc447b843a17fc1bf8bb10cea19ac181921708f600ec04a876108fa1f6c2428b630b1241b44f0848f217615bc38b86ff16d2274c38f89e2890b10ec02f447b96ae2dbc5b98589135910ee2198bc687db265c4cf437f87da2ec498b837e87db0fb45d8437f85aa19ac5d880cf040e0dfc42a42d597620b540238f37019e11f410386f085ab2ec416a8dfb17510b565ae8bb109e20f1c01c830506060be418382d105aa42e40c18b7d17ae4c446ec8b97253e04f45e78445089a137c86d84750ec615945f78e191f6a4e7c36e932524490f2611786e1168d0f1e9ad8b6a878b46ac9a28b22878711949b243c1805e3aa21bcc85b1d7d0cfe5c492f517210af638e894084df3afc6eb8dee846b09ac22e857c846721c479a874a83e70f9415241e99bba3dda0ecc57d054610ec84587a6836f1f5400b8f8f0bee3cdc20d84851eb503e61e380f90f5d06762a98f28816f2d9c23d409d98d6053c61a40838af6086203ec3871e2901860f4806080f700ec741841480c3269c0f98399070e08cc19680b7134e0e6c1cc81f3013a018403e81b70e1a0e1c167807b140e007c6f2407b86f207645b64061865a269c0f9807d036e1c340ce839907360e1c1ce82cf00f613140f480b701064d245338061026a2a8c2ae823507d614d41bc423587ee08ce1e78ee683d3) (ReplayFast.packedGroup 6 0x2dc1a48574890f03fc01d8581044208a4699821d18ba121c7638d7b0986104481987d70fc6125c02b8425095e053c0a08d6f0ad202da261c433092f359c25d913c890f08a407f8c5d0b0208845ee8be101220a3467480d1090e359c8b090231add121e01d845708663e92158c5fd06963c5207fc0ff04420ac42d185a11a550ac607f821d044208942f985810b4634a48e890231a5d07a62cf853f0c4106c606d802a81ff08747ea40b7890e02dc0d8821d231d02de24381b1016e342c07f8d090446345c0f490791a1d07a605b8d0b036203fc68482231a2e087c68685f3189208748e8861f0c42344c2c086dd09323db43ee87e11c321d6c6ff8d1108be4e1c23a84df22a103fe24380b71a1606c410e85091a2e089c68684c3009206346248b9b172e3b4407f85df0bf234640f481c1071e084c13082b11f1a343a158c0b71a1606c410e84870a12345c32a82271a1a47046898b9517320ff476a8cd7011a11747bb876b0ee21db43b987d90f6e21243ac87e7092e138431c8d11260234520f4c487016e342c0d8821d0a12345c1138d0d2382344c2c085a91a1e3b547b68cd703d21f5a07fc487016e342c0d8821d0a12345c1138d0d1da247046898049031a46c42618c4917362e5c7748f1707aa0e3c0e08ec90b0216a42cb85a703ea070c6878eed0cf2042407f850d1daa3db406d810d19ae0a2c3eb903d08c60ac468845098be6304471d90270b460f542838622890f06c410e80b71a1632141108229044a342468b8d0d1f9e17cc24385a31892343c9298d13132e3f6486d849908661d8c6888e19080a117c80744c38bfa0d2c78b44878be630440c685af009a3d22102c45b04d61c2c31e41b7a66a05fa0d8c1b71a12130c1028c49006a121c64281b11a2210cc04a87610fb614247d08d128a13121c6428205189200d404a875d0fc61d843ed87590a3239a466b4487836e342424381b71a1206c468885090ed61db43ec87590fce14661028c490362344422b843322be16d401a805700f2077420885810bad08160db8d090bce0812284c0b71a16379c43482611dd63462102c1b71a12321410284c3a422343a102c2051a3200ec0db8d0903623444956846319ae4054130818d1e1e17e410a92850c99081601d81b11a2206dc68480b71a1602543ae8ddd255a21a466b41b1836e34240d8819701be21620d8c1b1036e34241028487a34e335a102c2051a2e06dc684845f18922e6c5cb84871a32170c7c7914b22224bc425d84c70386174c9398e62890f014405b8d0b0caa17847bb826b233a1dac3b888370f52184c15287231a3506c66428c49040a345c05b8d0b1c621d9442481b1230241742358d191a2a16d432a85e108b215f431a41b1990a31241028d17016e342c718875d1bba06dc6848b9b172e335c0688f771a32346c2e18f8f25e219644dc847d098e06c42e94205836e34242d180b708be11d42b284871a32081412d8fd4840b485c62480b7190a034482e913d24b23afc68a84af1a26346c3ae845909c21c2c1024487a42e45bc8c080d0836f06dc68b84871a3217b423184c31a2210147f985c31f1e191c731857a8987121c68c8463036e345c2f684c30a123f346f892371a1e321466b8041200e441a284c4c3090e34640db8d171892118c05b8d0b17362e5c2908de31a1e14247ed8c848987121c68c8463036e345c5cd8b970986312421985211a1d130e2438d1908c606dc68b85ed1f9a37c491b8d0f190a335c020901504c242e48b2864d1a2a346c7278d13263a45e41238d0c890f06dc68b80b71a16121c0f28c491f9a343c02084c319ae09ac28c84c319ae11740db8d170be602dc685848703ca31247e68d0f0082065c78492b1270e12bc642856509be152404a8d150eba1fdc2a0857d8e16346a261c0b71a16121c0f292371891121e0db8d17090e31247e68d0f008202dc685923719ae09ac26185199a2240549118c84898702dc6858487189248dc66b826b1e12321428c8e22890f02dc68584871a22485c22f84750aca459485c8d131a2a346c27084590e16195c8d784c319ae10b406084af190a150440e8ebe8aa7014488a87691c0d153e38586571665121e0db8d17016e342c5cd8b9700ae121c6428fdb1a1e346c32b823519ae1194290c5a1082e100c80284a5094242e49928fff0d9613fa243c0b71a16121c28cc6571a35121e0db8d1720f2343c219850900ae02dc28c8d0a836f121c64281b71a1e42e468a8e290b02303424780b71a16412c6898d1b06bb13847ca86e10ace424c41d41d98caa46ba0dbc0b71a160d7462481e5036e121c64285890866344468d865903b242ec2908d1483b302dc68580c119ae01448d781d91a32098474b4521836e0d7462484331a220ff405b8d0b03ca378c8b08d191a261784824926708b213842b0800f0f690d762438c85008602dc6858b9b172e3c240658f031a22378c66b8d1904d6195443487711f5e1ea468682a507ca346a0dbc487190a02dc68581b71a1e162470a87df0ac237bc68c835d26d231221aec0b720ea342a0dbc1b71a220d746248057016e342c0f28487190a14246f18d190caa146611a8e0519ad142602b80b71a16079401980c100f2335c3aa84571bba1f8c8af8de71eee16d41308d1908c64a721aec487190a0d749b48d1886bb121c642804b1736)) (q (ReplayFast.packedGroup 6 0xa400e84072382095c6728499126215ee25685a727210d9615e8ce919be0d941bd8cdd19da196449d437b88063384322857a86cb0af4674801d11d6089c118863119b90af615e844b17022df41b283678b1618821b2c083057a112c2048029080e2e045be861f0b3e0b167aa8678857b091c041844908862e045be861b0c3224ec49b8ced057a24c47d386c9128211d439284cd12790af62018ce1081a24ba041c5a901060af466f8ced0dc633a4162824319b50b1616d8cde857b020c10e8cdf19da18f466e83e507ea16a43718ce908063384225802912260af44928367049231fc01d80990eca1ea4121821b19b64764130893d0e62148215eccdf19da18f466e83e5010608742d486e319d2100c670833b049231fc01d814d0589020e66f8ced0c7a33741f283f50b521b9467286e319d22a6c475808306f60ddc1b28c7f115a244c49281571fda372415e893c8c7b33b466f85a90dc633a422591d68b53337c2018ce10b5218f4322857b047a33a2322c40319c21014671801d004610cc6fa8c448c7b007447c85f719d208c4318ce0118fd17de22586208b5333b466f8cdd07ea0f9449f458b8de61be4776457d8806338422580291de606c22bdc05f047631fa2bac4e10dc240aa2b4c18f04fe48022a4c1e50066154a2a3c1c9052e4bea29fc1cf0c6639d2290c3e5043e0a9228cc49907fa1444404880d0f661f6c2ef8fbf1ed9143627085348987194c243449782ae47ea243c6e1251a4e7a1bac48f24110a161148def106a20fc6ee87671c0e00048ad41d9844634e20d6c22303ca07620ced2bd0c4104a61cf83f2824f05ac89984e90251042688491328163087407f8c9b0162354410f8d33024e463c62e80311c5e0304674805102120124146819d1af63ddc3b5876d0fb21d647d0903500f235bc08781dd0ade3aac76485811fda3cbc209419d9c5e030402480a5031a17e47758463050a0a0478b819d1ace3d847f5812f02c106762fc8ce9200e39dc3eb81ad1f42055c6b74109851a463c62e92111aba10cc6b38d7d1b360fd402480a5031a35440848eab03820cac17586650d2e1a740ce81571ade1b9424c8b0a833b05847d4856f16c9042622f8d7d080a38bc0608ce9011a0124052813f231e31742d38f311aea116c08480b702f744cc0b584e91efd04261fe8bdf17c6055c7078d6f089e138437285670932177c84a40b181fe326c10e8edd016e0424674817b1aba0dd462e805107fa02c42198d6708be35f485c8d75226605ac2748e170ee21dbc2ef884910324e1c2438d7b0b863e3c3238e630339121e22d86570e1608142a385b5033312bc21540b181fe326c0588d33043a3b7405b810919d205ec6ae837518ba01440f2804107fa023c88a87570fb210440cc80d500290dd610e80ff231e326a10bc05b0f0105ee76e80b7021248f40ad8d6f181a012c6748bdf17c63e342fe817104c24dcc6ba846106e9042676e8109016d05c610a821703220d2c7dd410988ca030405080a31c4e005c0ad8d5d017235bc0b2923321cd02c607f8c9b043a06340248109236202c2084c2b1031a012476e80b7061e0c2408482190426142c223826104fe034c0528ce902f604fc88580df0c8235d2084d1c11ade06340248edd016e121c0b881c0816302c40848487867616048e08d6f1dba02dc2d48d5d03633bf43bf8f6c821302c48e08d6f031a012476e80b717be2f8c14682190426111c225844d0bf2098408480a51af604fc06a91a719d20a2c88583dd1aea158c2af80df0aca00ac0278e070ed6202c94485a91ab902c68e08d6f056206340248edd016e2f7c5f18eab03820b5c17280d5028a3bb40b88219225e17e42fd8d7b0cf2084c1018c5d006202c46748f7724221dac6ae8775247d02c66fc80b1036105c60a280d505ae0cec1c78efd247a1e0c6ae8777093200fc07a40ff844208a411280ff1aa234cc0418171008a4aaa0b8c0ff045208946a882211a66020c10e8c5d090e359c24b8d5d086605c413092610ef202dc2fc858b1af505c669984331fb235bc01b81710032130405b81410b16024c6bd875d1d8e37746f38ce882e310cc7ec8d6f17be2f8c16f8ead03ba07d43a587570eaa1d7c6ee90d51bce050467480b702e23aca24bc22901fe08849088d32890f31742438f151f861de419d80b704c2050424b8dad1ab9125e86a875d1bba376c75c843909d222046ba905d19d1121e62e85df089a17e46bd8dad1aba121c00c849721aa04fc0a090d3016d125e3b2875d109237747bb8ce908d641742da8d751afa116432b914c890f36b46ae85f91af6113496f8c5d056206345ef8be305be3ab40e081f505ca19e424b90d50eba37747bb8ce9098637e406d84971ff6490a041c22901fe08846998083024f48446ae4083890e08a407f82251aa2088469982b117be2f8c04186992569020e10e822901fe08946a882211a66121c04182b117be2f8c09380b71f8617ec0a786791ade1a4c91d41278282020e2c0803b21aa1d843ed8415091e1d746ed8bdf17c6408c6b7856f0106149c84e84df09e63c5496d80b6810706340ac80b701aa020c292844d09be049c78a40838dea0e5c04144878076160411480ff044234cc0c682251aa208742438045040606e48118d6f09de125c86a87610fb61054247856f1ca2149a24bc13f0282) (ReplayFast.packedGroup 6 0x6921b3c44b04a60d9a40ec5890361206e17f8e8686db288c1b68a26901b00a410c47fd8692091c86f47ef8bda118c32647c389c2159c8ac47ad89c2053c7da47a3a46a14523d0d0eb1ed9135635384d48f3f35541128d468f2f276c09d4783981a38a42478581251a1452000c655045208d413580011c411e065aa825e8eff01fc16a8bbe83ff063411f81fe8ef33c1c3bc8151192d1de67838c908eaf19f435a4685879e0abc1fb42dd8d0a066c16e87ad0ead1dd61cd8e5a8eaf0a3c8f8474f81d622ba386c63d19251bc607388bc8ddf0cd472946ed86520e641f845af8b5e187a375c03922451b1e2f686468d7f137426b86b924f119767bb826b08ba413a2c8c769222916362c6865d0b211ade18e87b08d671ab494046b1888a11da341c2470c41196e01d915a8c8b2cfc5a08735161d0dfe247837e801b37742f087b3001a381a31ec141016d18c688f91e1093e1bd22d4d2e1223d0fbe2f9824723a10dee35686ab085501f612385f31c2601f49294251a2b6377c70341c784423752041c2ff05f6060a03ec4ef088a400a030c40319c2018403e85810c6233740418c7f01fe1d3a041c1c7048a071c041844b00520074126d34d0149071e1268ce90106112c014801d038e196c1bd8c7f228602820e3c3f50105038e16d81e51c1501f61268ce90106038c03e8cdb038e337c2d4822d11e60dec1f7832905b6246a0e3c083089600a400e81c719ba196c63f825101420294159838b0435071e1268ce900fa336c07180830892009c11188f3073e0e2412288b302764c0c63f407d838e08fc03e41c7838e007401480830c7a16a41f741c7810600a400e865b038e31fc0de82b91c4918f61948331037d16a6041857d889600a416240e3849a33a4041840319c2112c014801d0b12336c07181bd037e071c1cc832906c9038e2018ce1049a33a42c48cdb0106112c014833103fa038c1b2c3ef058b0f3415ec3cf0435038e1268ce9080633842c48cdb00fa087412b85a918fd01f6041844b0052007403e81c080c309346748083080633842028ce3005200740118433188a038c15e858919b621bc101811700c206fa15ec0e3049a33a43228cdd19da19644bb40e3880a338c2018ce10c8a33742198c4506ca020c07183f4849b020c2018ce1080a338c2258b8116fa09342198645188a33741fa83650b161874071c58101c509362018ce1049a31fc01d844b0812110c5c08b7d057a10443f08767058a187c30e8fe3043a162c2be42c588961024014840717022df431e86210d260b1231ec40319c2093463f803b057a10443f087671fcd0af62c0824d18fe020c2018ce10896187c30e83a1057915f68708098857b06541fa424d849200740528b8116fa0934650863d02aa33942c0857d016d093600e80a1227e020e2018ce1080a338c0418cdb0082093415e86b10d0633743598c7f0492463c7c08c448d671a0c66e82bd049a100c670808319b6010407f90188d0709342018ce1003a380434146b188063384126808319b633a470a87e10ece0104221863119ba41d46228df10446025463f4631803a196c3184683832a31fa31ec58b04ba2a6a15ec08319b6100c670858919d2160412682bd08962e045be861f0c3a162c66f8ced07ca33740ca825518fd09360418cdb057a100c670840519c6112c5c08b7d086619146228cdd19da0f9466f8365049a16042c48ce90c33162c30e4365843a03fc8c78c7e849b191466e82bd19da0f9466f840519c6100c6708433188a038e22180e31be231fa071c40319c21124204840717022df41264083857a100c67084490812101c5c08b7d01061604071821d038e33741208c7f19da0f9466f824da04601ec672848f0dea21420e3c24d0cb631fa071c0830b02100c67080e318fe00ec0e384110fc21d9c1b280ff0129071e041840319c21014671840900520074203802317022df42198c45040602142d381b90c323a4a071c40319c2101467180e30866071a071c0e3038f463c62240e3880e00742d185a70806338467480a5027e16040c9840519c600a401a805708221f743f087050eb601e40ee81b905ae038c24784ad01ea46fc06a80b681c7100c67080350b0210443f0875b0fae100c670840519c6015c00e803500f202941fd88ed1106250c34180e3093612640e38ce5228a32847f6894e81070af40418c7f0c7a09042018ce1080a338c014801d037a080c622869f886623b231ec08318fe00a400e821d014a07040de863d19d21a0c0fe8cdc8d0708742258029044e337c33bc38f043118f6225861e8107020c07f83658cb63372041c029003a0d942d481bf05ca1a5c0414365889610242038b8116fa19e41b2867719be3eac31e46778b16096454d465b88063384322819486cb33a41b282b119be0dec31eccdd07ca33b22d4c40319c2101432d8ce286cb100c670840519c600a400e865b03790af6204840717022df41b285a918fe0af431e867705ca186231ec63d057b16a463f82bd19d2100c67084490812336c2c4822f126e39ec2d98ce50d321a4c4284677880633842028ce3005200740e081bf043a196e0ee82030466311231ec3650812101c5c08b7d0b4e186615886788b530af4674840319c216a466d8589126e10242d9869b12261a64498836501da1264456815b19c916a61b2840319c2))) (q (q (ReplayFast.packedGroup 6 0x3ccc7fe467f88961024014844325fe086c4cc867f0d4e17444da8fe30d9e3ff233fc999089600a410d8e3b058a017c20484070cfe24f44878dc91c9e391c820852f135a24ec8f686950e7a244c4988935063e37842a688c51d8a24ca487c81d127519fe162890f00be19fc43148258e52262233fc999089600a410d8e3b107e017c20484071b92393c72390410a5e26b48f68695136e24744c2895b0e8225ac33f8de10a9a217c46489631c7e20924dbc4030e7e0a6448f8d9905b63602487c999089600a410d805f088623fc4db890f1b924104484864b0e7e173c48549b78e5a24224dac44b0ba218722fbcd490afb0f9469d42c5907e112c01482c506620d942be82470bed26b622584430c96173430e457d858a0cc441f844b005215f41f889a9871a269e1d082189343112c2e8861e858b26842258029058a20fc1fb49a1934220fc4d1c30105f2162c1fa49a1907e017c47088dd0e621c7c46f86ef11c526564cf899511c1267e46e83311275266e12383f09333112c01482470429265639888de93230bf471548fb8ada1c5a473c6a90d923bb230cc44b0c3122ee2e881b8912b242448587311219018615b8060907f017c41f889521da0d9a44ac44b04a6188435386a9112a22e640e8989130a1ca449d4895871a2162441c2b7112121d602f8e5523b21b2440e47358896112419a933307e50a461488987130a1cd449d48738046110c15582b7017521be437896d12e21cc44b54871917e22dc39888bc90df21bc4c3873d131521be39b87331309219e4a389510e6e2532431c81d13121ca44c2483f80be218c98b883e90c70074431844b1f56100c35386a916e22fec60b822b047a23ec47a872511ed218e066905890b3112c014823d0431207640e872d0e7e263241fc23d107d213e427872d0e72263a427c9890e46261a426c073114520764a0872512791e7e03988a685230a4449f873112790a4639f8739131507e639f896c81c7017c030c8930e62225202fc4031ac2017c6be884d00760a4440e80610896187c2c080e30ec21f6c431841081c721340718d470896018430f85a30c4200ec8de80951812302c2c5879e81c72134148802903f210cc07141f9903a3182071d2190329017e2018d6101c6213c148881d10c6017a071c84f00c2038c2018029003a330c0fc85810b123d8c65341f98806038c6618291103a310c21980350822213c3eb840301c6330c148881d188610cc278894d03f2320a427c0e3193e100c6b0881d0522218c6a3822900c223b240ec4051ad62074011801d1be920764268403103a3584225802900c208541308d47007603fc80a8cec903b112c030802904320b4400e8bf31e050d662b792b2855b0cc4342406181c6327c10e8359225a1d74156884f00c2091c6be406180c210146b58ddd0896110c40e805f10b2351a40ec4051ad6379c130844b005200740118443086631846fa8d4710d22072427cbef17e610146b58359003a213c2198f0318c1213e2028d6b043a0d6489687610fb6219c6be82ad0eb200ec2248029003a44644278411091e34dc2c092ad18c21d2c0ee9271037e0e9c2958fd91ae5219e12382ac87d339c430e42ad88860fa415683e9003a008c6fa802307d24d64426829106b20654431c43318c10ab61568478909b038c64f41f981c6112c2218ddd0fc6401c0fc8cd487d3038c64f83e907ea351c148821d080635844268c61086608cc150892e909b20342018d610076112c0148443018a018480a826b109921462b6914a901b110c23c43e98522038c4288d47101a224489b82b5055a033c49d88dd12120d641f4886318850fa60e4832105220874896875d1bba1f8c5f68bf100c20fa4630906b01fa43ca428c0e3193e0a4410e84031122358442880c518c2218e219894c90a3100c6b0912d0eba377401d844b0052110c030901510d22136130881d9afe086c32690b91c9d203606388908d3f07542e44291880a35aa071c44b003a038c148880d0d3e03341fa825d26260e8c310469f803a028404f905923910a460718249052116461cb82188523007405080cd1a8e03044338359080a35ac6308061006a10cc34f8291053616446f3480d81c6112c00e8407101a3554426881d05a2214405088eb0c3e188406686cf1a8e39c410f8c0a90a30924071481d81c6249412480e3127621344068d550896007405088eb0c420d5c06691ed10a2351a406c0e30896007412e9313101a0e5c310480d81c6097440643fb8662271210bc0ed1261038e6be80e3042e355412b8f6f23823b5443383590892110c2028d6b18c202dc6b9806108664d0c7d0928b1af21f5c2b29166842f44e46a38227080a35ac4338c6106b210cc12088ec81c7219c1ac840510c6351c10b8d5501c6089c6be421790c6351c433835908960fec014801d080a091476e91c301420864060833b1afa21bc40e843318ca313463e8c470082115c10b481d9b2636ec40e8d2490df219c6308d3720ea0d62071cd471ad635f46308d37006a10cc2c480e290db3c8c4984867888637c2431c01d1c010d662018d6086af0d5c475835f12250d5e1ac835711cd2036225880c86c30d7c1b088f890b70074050839f013d216680388691afd215614e88ea90a30a74469484d8896168c9b5483f889600a4203861f0c423d5473848278022) (ReplayFast.packedGroup 6 0x93445f868b095a1d3a126c2d703b622f409c8061115a066c02f84090806101c36e87231b6a23041d88e470d1e1d3a0f6c1db09a622f20edc061115a017c39f88b682730184456805f0ade22c43a188b6821b26144c4871d130d038e224868f03d9020e39b88b080c3112c0148083042a018412682b31121020e030888304990186126819b089600a403080e3021a0fe409c82b7055621cc95b915d271a086c2248027079a1b3c78f852d010604da09cc19b089610240148405042a08647a182af1b8a1b3c7a285d4821b018422580291351038e030819b089600a4221833522ca20348b9857c80c3018419482cf049a112c22480290046110c01380e30d4e1a44776880d21721cd423a84f106820ae41f583870736134c263813b0db605f4105810d03b5038e0308329049a112c01482bd01c50186126819b00be04e415f83650b36194c1e780610dd90f3e2018029003a08741e78e011e863614660459b803a100c6a880610dda0f3c6c78e01045632fa1e7c1fd23d10e362219164857f0cd4126844b0052203415ec2b70af9082e85c87188273082c09c82bc8417082c126809f00be100c15e870d117e1cdc26988b08417093404f805f08060af409c870d117e22ac44b8737116213343a74139866a1a9c22584490886166c09c834d04150af6126809f0336017c22484090806101c01388710e1a26746ae813b0a560af437686090c1625ec4c586990e4a391c4c742bd80c2017a04fc01d013e0adc052424d8336017c20183f5049a47241cc838907420af41fb8335066621c469d82bf0cb2357215fc8a301ce247215ec44b00520af2126c44b005209341fb83cf042909361fa824d089600a41c6424d87ea0074014833500be112c126844b080600a410c838b06920afa376c8f90d1323dc39888f48c3323c446c890512320b744b845b98aa2393a2c6c4030e1915f61a08214866f18f419b438d871a08621b2c44b00524d3a162c44b0052091c10c420b8d723bb20cdc20b107e0b1419a858d0896066c30e859f058a082c19a86a70c4220fc2248eed0afa0e241b2457d866a112c2248e8f26620fc2162c44b033618742cf8621041620fc20382c50b7215f4738830d133515f62be83f48b73082c41f858d86060fda2bec44b0c420e2422483659ca61b6a162c44b0c42082c41f805f0806110c18082f91dda0fd41cf825d069a0afe38688708337082c16281dd107e0afc2dc89a30416306c30c82c5107e100c2be88f5123a0a3c0cd890917f22fec1b2457d853a0a5c472834111090d962c5901a857f082c41f844b00520e8415f833506c90afe41f820b0742264416281dd0c360afc2ff805f0896102422184050baa15f42e49081079e406c37682f9062e0ccc79988290b1a25f44bb872512f11636201840703421a242c6881510c21fb441088758d2a12b2414c91d123e1c94491482192ba256c39289608fdb03ac35a88a48afb0b140ee861b057e082c1d08619107e112c2048443080a0f4c36486430dda0fc417c83331e663e9c2be8297123a228c075895a8afb23f444d80eb1205082e10582470af9082e105857d8afa23ac1628619053a24ea2dcc029003a3eb221bc29100bd082e02f84370416090c8ec8290886f082c30c857d058a17fc02f8409080a186c49b893b052e195c43a88ff03261634410882910561fb42dc89390c86243c4a0872b125e24d421b84d300e62272105c249043a18642be82c503ba017c22584490812100c014801d0886101448989990c3624dc0df893b03420a5c32b8bf91b122fec65188ff1b223f8c1058ecd1b164d446774999889618742be893f058a077402f8403003a008c202893b05221cdc49a84d3125e227444c808500e631ba43ac05f0896102422182cf23b20a4440e861b10ea1aa47f14959823e34724aad2c30336067c48d4899927e017c148893b0b961cdc49c884d926a108426389328c3320fc2018d3a8afb20fc20186190afa0b140ee805f003a008c44c808518ce1e7c39c884d12991e7e3cf89509133017c2be83e10522110c26984748c3315f41f082c503ba017c201801d00460f941508d49178618642d18d2b03ca315414889870e760214269896a8c33100c5df861890c7218c4c7872f12e1218e39d872312e915f6201857d17862efc2c5457d8806352441f857d00bd19fe2218474858b20fc02f8443133226d4162867f099a11d233fc8990d4e218c33f88d70b9e256c4a189590e8610844ab84c712a9226634586a7059e162c77686c91132238c39688dc91334df44d0467f8d4e218c3458403088619fc2e78899135a3bb436486c70afa36ac6cc8657131225344bf872f084225ac26389628afb100c2be49ad981e0f9460a4899a1da162a431c403080a30742c589ac8cff234433f88d909a603ac44c467f8e862372162c67f081210144db82c50c86174a162c9b5058a218c02f49b7936a0b1402f88631332186c2cf844b081200a42038e47043126d616288d300be100c2218405127626d440e89410b9e1cac49786c7127224d431584c71b66108449949b5933219fc1ee90b9215d26664cc805f058a26d414849ad880610146ce83e51b4d2666162805f136e234a33fc2c50cfe234c02f844b00524bfc10d8999137226b446e873f11bd26e602f89b791c21ce446e49ad8d4e112c20484430d9e)) (q (ReplayFast.packedGroup 6 0x2374484831d05b90cde450831d0c31092e20384090d1e391c225802907320862041c05f10ce0bdc19a810d03d6394c35383d307e60184146807f06ce11242928337055e092c15e868d0892102420380271c8e1dd409d809f132e020c45b433780c2017c0748737027304e44ab432592321cdc48e431b86360b72190c16b016d0bde21b81b500c2017c49d8737126a133426384d3126224cc44e892f081a11fc07d89370ba2172c44c88d3127212d419281cb100620bc3cd85bd0cae47d215fc8f10e6e23d20f6c8910e6e222a0f5c9890e6e25d2086c05f0e1207ac0f6810c823f047c05b42ab86520f3460941ed8e4a1c7c4c541eb8e12017c0f682ab099a0bdc0f881eb057e24820f8c2cf03e107ae02f871f0556133417b81eb12390bde4af871f12b50aae155871f0e4225aa155c9870e5625c2148c947099a250a0f8c6a7089611243488eed0db60e1c7f641ed836a017c49f871f127506d602f81b50e12213a0dac05f07c20a440da898f00be102420382ab0ba21a342e588e11c8e26040f6898706420a840e5892b0d46131c26982c90776259445380fb0f5e1e543cf81f0855706d4030805f12f607b44a8840d099a257a0dac05f03da06d426682f700be1ce4155806085ef017c39c8409080e174434685cb09a6213c4ad88dd114625fc2638e4706421a8c0e58963125211fc07d82c907760bdc40284b508422532155c0e91299085e4a9897d081a25820dac05f07c20a420cdc3df1b9904e6206896881d325dc206895a80c3017c030813901d2085c0cd81b5066e0d3426682aa869b017c0da834d0272066c391892106ca039c453436581d2017c10b81b500c2134c19b434d827203a40cd80611226039c076889d09a224c219bc863128224fc390893483430a7c0d041b5871a0cda0cdc19b089600a40da8391069a0fac1fc434d836a03a416786a70812101c37a8fec836b017c10b884f01d21a9c16786911dda085c09c813f00c2066c02f844b0892100c2218941127e1c8449a81b5099a35741a6852b0dc636a210bc21701d2066c221868b06b71b248b286fe842f03a409c813f03361124201835b09a214ac1b28139042e03a41ad84d1124203b44af435b86b604e409f80e9074a0ec21b2c3651ab90e962248529099a14aa1b2c05f0dc2100c6ac435b8272085c45380e71241085e0748139027e11242048407004e1a44723813b036907b60f687390e7625aa0dac0e9027204fc1978fed23461632074c06100be03a414841af8892009c09d85b9026d03a6030805f01d2085c167869711ce207441282cf0d2e239c09c813f00c2066c02f801d12821c9c49a835b014a06bc1d388d307f20bbc19385010a3e064c0da8931126e1d5c33e849c86b7009c09c813f0892066c1c8813b0b19085e09c80610806101c1ad8913042e03b443a8930842f017c0cd806102720e941b289410e4e24d428f8216874b100c60f893b0cb21dfa1b2c6c90d523bb434a821686b7017c20184070e821ca439f835b0d2a12b428f896a86b70d6c19bc19b07f204e409f8403003a0cdc0cd83f9027204fc224802721a50cde8d4833686b704e409f84490a4e0d9409f84490806009c1558de1026e37241d2835b122203b4493435b86b625621d2c8c301da231a1b2c449027e149c2048403080e009c37d82ab0d52378472386f5026e2e84464811f12510aae4b080ed124503a609c806100be24f415583a50a3e25741b2805f0272018449e82ab0a3e257409f819b0892009c1c8813b079e03a445243cf8d2e0b3c09f84090806101c1968e9305da1bd48d18ba302822dc21c8c6970d9e0e4438043a58806101c43a819b07f204e42258029079e1b3c1d283eb874e08621e7c95d033604e437f869706c90e964ae836581da247a155c2ab12d90a7e14f87430e5a25d215ec029003a22ec0e041f9855607e44b542ab8e861d044c2429f93121cbc4b54139871a04e20f6c2ab12e107ae07584d3114506864a0872b127504e609c81eb089601840d0829f127d0686201805f03360f3c1b282bd1b6a01840f682af126e0fac46981a1033e0e921f5c5cf127624e44978737109907b602f86dd03d90e9647583a512250f3e02f86dd00c20a4402f819b057a100c6da86dd00c2112c014893b0e6e24d42638933079e0e9433b43cf80c224bc014801d113210840df85cf127107ae0f583b180be066c20190bc86cb363c3708d8a857b100c2028db10dc236ba0f5c44b03d604e414fc19b07f20eac014859083d707ac02f81ed80c20a420f5c13903da0a7c0f542af8812100c15e429f853e24841578971099a257c15fc4d301d6229a157c05f05571d0c4c3429f874a3fb20f5c1ed0336100c014801d11f20aac0f5897b037a07f44c3829f0c12367a0f5c19311f2017c20484070ba2172c34688e11302213c4c383210536072c3518e470e8607ac49589710f2a0b241dd84d3098e1ebc45380fb12c90aae09c819b0812100c15782ab057b1a342d942af889600a433b91d8855707b44bd88f90336100c49081a31b1e18244c341ed8272066c225802907f21a2c37f86cf075608620edc409080616cc2e891e8827301840cd805f115a04e40ed88bd03da1cec39788bf1182093634590c483db07b445581db117a3fb435382cf0d223bb4158832e83db22c40ed88bd0272100c20381ed112e) (ReplayFast.packedGroup 6 0x21b4074872d042d07e645b88ad0e5a23020d7c6a70d16102420386790d9e162c42c83f482730a8442a40e38272038c406840908060074011844300be043434988b9033606bc15c82ad06620fdc1fa830d07a20e8c1d0858b017e132c10185b2835f038c02f88b9033604e402f880d117204342258443080a39cc0d783f50566193492a81ec835f1a4c2048403005200741d0839d0b1639220cdc2f9060611fa09cc0e30806101c09c81af0335071613581b3807640520d7c44301c604e423a851f0219066e43a810c827310dc14880e3042e0ee407440e38336038c2ee880d036a04e41e982b907ed04e60da83310bb9038e201840702720ec402f80e303360a44074873f086d04e607183e103f2017a071c6a90d9206cc0cd82910272038c48d840d122e0f340d7805e836710242038420835f247439e89188273066c21b893d074e0f4c24e40e38d92066c14881af074e03a443683d300be1cf409c90cd01c506064cb84b481c7203416b84d9227637cc1aa83a10572038c0c041af863e01fc146866b06060be4168844b0052017c0d789a707e1066e0cd82c70d920c0c22188fb08e906be18186c90806101c0fc87171bc2153429788c5126603f43ff89310a3e12b20cdc1b3053a06d440683d30106262c18f81af1256066c89b8ee111f20d84268419b81060f4c16b844b06aa047c31082011c66066c0e288ca8403100c54391e9040207f41fb41c5863e112c204852f0a9a259407e81810ffe064c4af8699038906be0418409080e1b547238e4f0b72433434c852f11962594762895e823f020c40683d3056e47241c4881b117e06bc495811f2712232a14ec86f00bd06ce0418921036a1aa41d286d512561a6c4c3898b08121014194839906aa0ba48338193036623e447085db06c60a7432188bf121a308c4ef895e87330ca41e986a9074a1b5449586bd0d36262c4c3880d08961024202805f09d6190c44a83f307ee0e6415c81c511c21c1c0c987bf0f32151a275c329101a0fdc15c85da89a31eac47044b9a0da38b41eb44b5915e103445942c78d26239a148c2910cfd027e04f880c83d70acc0f5409f8566027c4064291929a0a444a782c712a60ee6392805e858f253425a8291129e203402f873f125e0ae41988e5285231594163895301060a444a884d309710b1e25a85cf12961a8c19c894d101a020c4a884d3113e017c2e884c70e5a25244a2892f01f60ae41568e6507ee240448a83b9039e14fc16386b6896b12d40418950896b12d44a7894d0aca2034225802909a6017c14884b912a61cb44978335068214b410d44b9913e1a2c47382cf01d6245225ac6af0bba253402f80830e7e1c944a8892f12a61a4c1e988e7093b0be423fc07f051a0fda21bc95d129e10344bc4421859e1a5c33c43bb8b12349a1b4c36911d10a7e1df83bb125907e60fc8935127a1cf449d41a183420a7c49a43eb844e02c21e7c403080e12b21e6c403080e0ec628f8874874f1a5447343a58812101c167912a873f0f5460841b5836a020c49f410d810604344c7410182024e021c8cc970dd23242155c4ef0555092e01e824a834315940d041db8d1a076a1c6c5f30ff90e1e01a914886e3090428443678d5213d2098c27f02610d961b88af6869b1cb45a841a3806e068a19bc3d31c79020e36e8082864f006c7e840ab805e02aa192ce7325e10bde01b8fc485bb0b3427542bf89de424215ec5e110450aae33984b8849708ac6e9420b806e3a820f8c3fd211d07b67398f38834708c4965419f8446499a094c13b132d027e225802903d5020e04182f7021a017c2048405013e0f4c094819f07ee0cc40d193271215068e04182f700be043404f83d307ee0ca448f8333114a06d41988995062e0fd41aa82dd0dda4724378419f810604a417b8443033e237c15c8478833f020c094805f021a027c17b844b005207740cf81a303d70adc10a41a38106224a0cfc409080a4c9a094c2f700be0434041809f07a606d420484050cf61cc44a68129051a067c1f983550346237419386b510be1eec0f59327112907ae02f8891056e1a2416e8e45123a0aac49441a385ee017c0868083013e0f4c0da867b0e622534094828d033e0fcc22580290d0a464a0cfc409080a0ccc4cf88a3219e07240e588950c8625fa094c05f0e620bdc0868083013e0f4c0da83f507ee0d541998329133e228c48e87ab0dda0e7c0738870813f263439889888107020c26682f7066a1a9c0868061013e1cd41f9830307a63bb4346821681c7255446d88d10346233a04fc083099a0bdc086809f03e2258449184d301d622a204fc3550106133417b83350d4e01841e98e53051a01fc1b380e3033e027c42d809b21820d0415e82af0251067e17b8083066a394c07186a700c20a3403f836706aa112c2218479018e0d0415b820b1eae13340308029003a06f4197801d005206f40cf4129825207ac20688ed1202235418d8914833f04a40f5840d129a23b40ca88d50c0e067c65241eb920e236c479831b123504a646b890311de0c6c48b40e3899a01842e882b9111a221c206888881070bdc19a810d00be00a400e8023004e07ac7298083057207b2041c2f701061a3c268833500be04340f58e530d4e0f4c1f98061051a01fc1b3835508121014125832501c604a415f81db0bae190c19b87371146))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1892110d2bf004a132a0f1c80b10fd077e1238aea828f09ac32b84590e16051c11091bd245e06cc3b2875d03c6077c3d488491bba0a94102863b20ca0f8c35185770b7605b43d846778dca19da342c9f300e62a6233fd1330cfb47345c7435f962a0d7c33e87410e5e2d3233ec35f162a2c743938b188cf712ec2154673960a2cbc3948b3288072cbc599871d16610e7e1cf9392851311c414484028ca311149b344ef844a13ba041c4ed010509f6328827c899719cc33d43778b46132a18dc377063507c604581f083d3164c0f4400d811a00320b8d2ff02e1083622f820c8cf719b482d42bd8d460af200ed0ed0039081632b8204890b02342424641888e19020fcc5ed03f119de0a98fb48cbb199c33887028c8f393c1ea86488c8b0f9458246439ab60c84670460b8e6e182a30cc37b0c3118ae55587210e662ab2295c62b0a5629ac3a08a508a571d0c295462b94c6298439f8a4e8c3340f483483148c171cf43a18b1e8c132cd439e8b3087c30f845288a1b052a28f21f0c3e105320a5c50a43e194220a8451c43df8c8a0f7c5a2873f16250f7e39c87370e622c421e2caab14b62a7a1b2c3df01c50d7e58a8e39167e1ca4587410387c2040c1b28afb06be2c0a1a6d1ab078a38dc1a6873116410f861f08af90205181e028845b222a1da46fe45db88d217b42e193668bab05445fb41f787ca353a035c7d500d607da2dcc15121ed07de81e81f70d764cba0dbc1b70171166e7b6880f24b9163624c87a08b1713849ca454785b605342a3457d8456088469c454d808e4d7a2a5c56709c22fda1cec39d050e207c73e8dc91dbd151e41380f488271604209453f82a20f943728e4121d20e62296d0f721d246221cec5ed1cfa091c1ce452b8e7a294a28fca7901362692284c25d23a108061249025003608021bfc61d06fe149227ac5811f8d13be0a9918886fb078c14a878d06fa0e143df86c3068913ae2b38d4689b305ac14844ad8ce6199425644d5a0aa0b42268c32b0e05132e12c8e08898b08c41148d38896b1ae42ee42818b4e3c020ffc5f9040601140ff8f1523060d1c7a782812451052e273814a8317090c71d8c11031640b223fc5f308fd127673180e30c8d0e76010839c88ff091c77a446d80363cda1b9c3df06e5000e16d814d0005113e954881e88933864224444ba32a34e2224d30f0c39110e1f28384887b20dc40586e91e4e054498d44378eba436a211c15321ed10860d2833b030a04e220ec34900c110267dd903e880f3eec35f4405a7260a2c76b8eab05fa4a0a201c7110c990fce3c8800483573b740d543f182a23542100c5f323a2080201ec03d02a2087c16d8827043e0b6c7c442ef85de12a434d841c858b016c162419d849217cc193819c879f137c16843cd8bf23f0a1c6c4f302b20e321dcc4f306a90ec6276846f05a10e9e84d852486a708e41a4918a85b30b643c641ab86a6353a008c01103550e9635186a508450e8e2f98e0c873b0a1c10a4399843e0b6c37283848287050c05b4369865613fa03ed18710d1007600e807c86c700747084361803a40da1adc01d0a950d5e00e900286ab00747654353803a40c2195c01d0d950c7e00e846c85db007482842e9803a380a173c01d1c250b4600e844e8057007401542cd829202da165c4e119310b1e0c2824a858b44247eb42c18492350a15cd0c7189d0ade32780b6855f0f9455a42ad85de476417384a709b9004e009843d0f2606a214fc0d51f050a761ed8e7905150a467cc8f7084fb09f423880bd1d6e008489085f9043601940fb8ecf06a60b0436a81751c65085e1228f9c840317cc0ce41f9a7361b1a0f7c04b1f1907ae0a1817a83b714dc86c41d99d5a32420dac02f006a324a0d7c1531e8106869798812832f05940ba8f9f016d03ce26e80f309b5060627380b6827317cc10d411f85960b343a4410d8d3a0cac17640f781fe44b2079c6991e21018e0cb91971df241bc2e684c500c503a62f086550cb9000e07b800301e5038e00e8f2926ee1c5a04fc58126ba1452042c4df2425020e00e84610ad6113c7828ebb20bd01868f9821a80bf15547944029845a0762013cedd016d008e35684d4803b018400e81b507c2007401183d30052027c042802707ee0fd402f808311f20ca4198899506aa262c3d58920810b00a400e829c8053008c406844b005207ac3774027823e0fd2011c10d003b038c09c868b003a008c10b84490886009c8b2847507f245cc9c68e6503b604ec0c0402388860d6a00ec68b0272110c1ad82170272112c00e80230886101402f81a109a61334263829101d2172c2e882af0c8e02140c981ef035e234c44e893b126624e4039862b18f106be350872d053e24a4451896312fe237416481ae83df250449689671152238c4c1829f05921a940d7c073064603ec0e58ded03dd04e622580290cfe038c345821700be133415688e702720cd4074861b043104e607182ad035e19fc40680e30d4e0ab42c584090896110c799868b11ce133402f821701d2174430d85a322da080409c8d39019a058c3bc81f8827304e449d88dd053623d209cc13911c61cb446942ad8cfe038c10b868b0cea15bc1628702842f0b4436786a70d163bb2100c357124a0da4488418180be038c0c081a1099a03a20c0c0e30d160a4400e83a1014a0f3c0c040e98522) (ReplayFast.packedGroup 6 0x6fe9b48c9b0862325c85c8499193206fc7b687dd1c3215d464f41bf96d62db42c08589191a01140c6820303fe487c0df479782b20d243cb4867a35a072a18ec659063907e623181f890c71b843e146458cb21912430c45707fe02343d985df200d19a633492e28b87118c23a85c3085d217e3708fb4835f32dc70d81ae90b7094c858455d88c634bc69f803303ca157214fc2451a9904be26f85f91e2e3b44097813f053e02da28dc1eb1a95080628d8200828305040bd8d7490b3315462d83fd1c2d215669e8d6501fe214a427c4f305a1213605b8d5b0c863a1241fc46306a9147612390b08a3717b423182d10a3614749bc809b216120a612a907e86d30da416840ad88b637743fb80ad0a8a098438487ee87ab17b4231911709aa3be21dcc46307710e7e6088e3b031a0e7c1ea46d599222eec5db86d4904f324c01b8520904b3ebc6a8482385b62bea388c4610e21204e1208812904309ac07f837881070564260810501ba020a082c1050d0d207673f9386902f31840d18c52902b08c46a5481389f613f48bd90a28b6316c46d64691819e45c40fd80450d21203e2c4930885db118417646919bea4a5c9254043a1ae010a1eac5f30486304471d818d205e0f543484661a6761ba49c545478b4617cc7e940f1828a03c20e4c28f03910b7e22e82de876b08ac2a3436d80724be2116d3170cc102a622d80a880830104116436b86d60db215fc3b5057d0e661f28398841b4c541064651851a2aca2acc44d0ca109f6994827c86fb13ec8a941c983920df2079c6b301e5151e01b854683d307a430f44d988b613621ccc1510731003622e800c89130ffc24484df0ab1203619586fe8da7399c38986d30a49200e118837886a74c1c22683528fff2f345e88d6f0d7a34fa3d7c039035a1eba3fecb5f16b6317435e8c508fdb35bc1428d3e8f7739c430f47b188be11742f0822f0c5e194c3b290891092160431a841b0b6a3b8a009c22306b9001e00380128f5f4be46a347ab8c3a46ec7d346618be608f4900901f1ee90d1633083448f431cfc6b242e78076313c6938bad17562e9c5d480ff0d7a071469982e71a5914865e08bbd1aba1af469d40ef8ac23e5a008c6570a41000e11586eb0eca1d843c8877700060dd400880ee8f3f03fc0e28d65028e35aa3cdcd27050a34ca3ccc1a31a7103be01c80ee892f033424b90f5033910be22f842f241e4e0a081c34d020635523cac4cb13fd0b9e22f91970b8217cc1738fef1fc51e4e75992c50d0d1df632a8dc08ef731546ae81ad1a551da66b086570ed11dd61f592fc8ed309ac62a8d611a923ddc2fb83eb210912e632a84b884ef117c13b4043819a11f402182071bea48e40434757840e033c94c92268ab319542f0826b00b621a48ce876d0e121f9c89a8558845b1624116926a8e9f14a47338b2a8e87314c8e08c4e8e7f13b423082e6873f0e3c1cf81b88e6b0f6c95f46cb9a721b2c6a3460f89e6183a37dc4e90df51c9e31a870b193d1bb6116849902a21bb2390c5890a291b0e1f582231a51183e0ab85288a27183c28984148c0708b436142df9bba180a098c18d026208fc16f8df88e2313e416846918d22402221dc15709e610ec830470784921c1a0c7d17d031d1c1e2f9802100da086481692008e0317cc9b646fb811a178440b8b8e8d4341347a640298052162435046f1898a350a192c1fd06490b8e25e856283070634158823f05c637e2091c0d502d6048c9688b8e820b3acc2608273020a060a36bc32123f11a363338e568c9317cc8eb46238dae188a2d5c5ab0c9116be11e85f30b5d192680984d48c8f00647c64469a48a355213dc2310d1901ae8d6846906f6170c23487d500d6007c13d86471cc61924226914085c70b8c33c46ef847a4c7236cc26108fd1326264913c8c471b64168418fa1da091c2f9847f06920864012818f03220a2c92b830d05f60f6c95f86f92372188a376c6e90b1241b436d87df087e493a36dd0eb20d9121627384848dab00046a846cb8dc61b946d146c7888a0072361c58925ad03be16d814d01dd1afe114807a800300046e746bd8452000404a467d8cfa4072000c76500021d7235cc3e5044a21e4152469587ca2c6a28ad1571ed90c760a786e11dfe082c3b1843f25d5045643a869525c503c627380d51f3e3bf428a80f101ea4dfc18e87bf0efa045235bc70923391ad61ff84888d5f139c2708d208d5b00e48c846a59dba34e2000c7a91092377400045e9850e17a440f40a9864202a225cc5e109711a86937906c8d3f16042bf469ba1e2203c7d0457787fa15dc7bb448b82a21632244c57710d104ee244848b0275180e34d800c8a6b1d743b185351c32180c903469d82aa48f21f6c15f07d91a6e42e853d20c91a4617e828a8d1f1edc42186348a8744f42a185c48d1b054c8bf81ae8a732b8453e853915d50fce3b280eb07e51a2644790448c77174c34f85dc87c719341f18f8c8b7749f47ee449d84c23a221e5d02f1dad072e2e184690bf2127202ccf011ffd000611486550bc209ac22e82850002381c42e886920ca471431c81cb22ee01641e587b08b3303d43bd85148aef1dcc24244098bde17c4204454d8a9a166477c43a78dfa094c5bd90e3074d009e0a2802689974e5c38983e38da60b421abc157016d0afe28486fd02b6097422382bf06ae)) (q (ReplayFast.packedGroup 6 0x45ec9b541159bc6118c2f6911705a213ec27e85590f7639c42df82b5022904be1fe8f72824f382473090b0821316fc73f409d99220fac64d839107f20fd464f83e5159d01ae85c81270212024404e806b0bda118c88b8431133a356c5df8d591bb2436c05b87631c320b4427d84fd1ac20a3c7204109813a01ac2f68463222e10c464982d11ab6356408485db1aad04265df9343021202da093d0b908c6049c8b2809d0cbe00dc035914b0aca356c6ac8d6109c23ed433b86dd0a3a3522093c09d1bc6049c0658c54824f324c04ed0b90139042627d84fd04921eea04ec09d021201ac218809100e2029c0e585ed08c6445c146807f024e09e490b4127824e35940ff8d62824f029c19f4109825e10c404e806b016e035415c9339057a17b423182d12296159408489ab0bb63592084c5ed08c60b4406a8d6d03d604240938d4d027e0cec12e9112857b035423185ed0866401c3eb8fa11ada07ac0848d4d027e468c2ae42b9816e32644cb8108825f10c404e806b025e0ae499c85ed08c60b4488b85db09f613f45e38d651ac634f46b588131a5a14fc3dd825d1a950ae6035809d086204bc2f6846305a2176c64a412f8bda118c16891170866401c3aa87d71f422f3c64b88131a5e37fc0978d3e851f1b741f441ff89c207ce24c81e9a20602b62b2914a813b42e403584630bda02740569165229615940f481f32192358a0f4c4630bda07a2056c09d00d610c423185ed229615940f4925b015a07ce24c902321b6053c2c084490ec502b68a585650122118c2f68d6d1a7e0d5407b80ff09be1d7442981b3015a02dc13081650fde11fc72781fe83d331641e79394813b01ac04e84631bc617b40f481f301960b442ed8c5683e7378c05380d1219232520f4c4632672496c618409da29601ac2b284311bc6016c04e85ed08c6445c0f980cb22de0b4426f828f1bba379c13087ef01c60c0c62c8c5b18a2318462780a90a7e13ec629824903d10a3e3eb880918b212647b684f50a1d07ce2f681f31bba379c835826102ca1fbc7278c99064211fc0ffc16300c107ce2f687d71012325c24c8f6d0b02187436e82cb0a1d027606780cd186101ae0358d5d10a20274035843103e600c432f80931ab21d8c70c857283e701ac2188c932672356469d8d5b1ac242f432c88671aae4d0c05b8edd1a9217dc1fa83f902a2089c4e58a50822b12d433c406b90a202740358114839703446f141158862118c6b78115057213846ba411590ce359a078c3e50dc60e12035c851013a03c403580a7022a072c6f18071012203420e5cfd908661264855828d00fe34c41928d64822b01ac2188d6c81e30274218806b01e235b424c8d411af2196437081150866219c6b24115964a045459840f1a6723262035c09d0862116c0788dc71bb201ac43680ff01fa0de42fc849d063901ae053828d032a01fc05b843300d6358a078c09d086207cc078849903fe138424c846308ea15944d580b70396219c14782b988662184943428f9ad619643708edd07ea0fe434a8d4a839700d46a386e10f8610cc0e58d3c83ff01c405380d1191e327c32c86e113aa04544f341f381e24ce422d83fd014e07cc0be832102be265c05b8a091f7a18047c841f3851a01fc0358c9508661a6c9228c9081e304bc69f8c9703fe07cc07880b683ff07cc2198f691a5e3dbc6b983f50c8a35320f9c8671ac504be99c8c96823f089c0f940aba57602aa07ec03522b61d843ac875d0fc637741148051011a115c0d9906b21e6099c13180fd006a0ff408f87e3045210cc7ed8233202e44641d2933f03ce21aa078c43308ae00d406a913302d60b143b592b9212d03962198457006a0ff4028808d2142183c24786dd081e1f7c3eb87e10ac237743f1811f0eb637f416990f3222a098c14784b10c260af430b409d81ca315404e80e518b9027642880f100760ff40728867013a456c114812f18ea214c62583b903fe31ca097c431045206cc1308463025e31ec24c814f0bf21bdc32681bf18c504be11481b304c200ec8ad875d1bba41ac02d84570fc617e432585b5085214dc29d939518b1027607880e501220ff40978c6d086231ac04e8534825f118c8b28c590932053c37b82b881e32144072886718ae107407880e50862314402d845708c6452c2b28c5918b6318424c89ab0cb21b841aa80b7025e3b740148c4e883b039461841bf9c9e3aba078c0e5267200fc2188c3d0932431c61986ed20da30dc3eb87dd248a376c3828e1901e230ba072c0e51aba44c407281bf083a34ec6ac865f01fe3bfc3b18e1910a215ce6ad8493a73e358220ec0a71a7603fc2fc83b9063e21320dfc0e526d2324a072c1bf10ce44c40728d6710a20c7669e865b07fa21546b280b70772358c0ffc14f03fd039689880e51a8603dc3ae87630ece386418e88511ae90c766ee906b17c22f741fe862706420ee46b7814f0932408c249850d240e1b042b986810bd50396428913108620244436865b045206cc3ae82611bba41ac0b280e5027e1de44cb85f9083907fe24c81ff2045039643682290366098402d846310da08a432d83fd01ca126481181ff063a35e2072c86d0cb61d943c8875d045200ec1fe808d0bf219347278ec11d5e06140728d2e90db0ff469f8d41029e14d624c902321b607fe270853481cb1d242c480e52155) (ReplayFast.packedGroup 6 0x1d943ae856124fa3d2c30a416b81fe071208cc0851a8a357c5f48be51ae235ec07f80f70ade1afc0d987650eba123c24a849b2462099c2b087c91bba35dc835832102d6059427989af1d66149c36e8d53027e421c30a82990bc617941a28380822f021401b906f1d021a642d081170ffe35c208bd06f0942016c22b83ff006e02340a790db20761d943ae87610ec605942b08ddd1bb638646f38261022e21a45d88bb51a86178478082b9208a02dc3888d40822f053c83784a1010a016c1ff8037011a2f9c6a28beb1af603fc9b08f0105721ba405b8d5304420d247788fba820302143ab80850b0204046af902324ca35c2080c581020249941a580cf1bee022408b8119045904062c081011aba408c8214101810a029c2c0803724ca040432f8d611ab2024c6eb93088203499406785810122408c6b9865303461a44103808907da35346978a8724d242ec96993490586040411c822f0e262b321a5cbc320462f4a142c5810696355c8118d6324ca408c6b180851ad234f4135828501ee359c3ae87a11bb6402c05b8d6b071a195c35c8d4a869702146b48bc717960d2c6b293751a7a0a146b382ed0a990d2e7408d6320de123c27091030ace35aa163c581058d04de1a9822102c6191c09b43258ade3a04068847c863b194c7ac42efa1aa40ec3ae81651bba3e2c1a94139957a04e2110c6650ce20d44110426d9c621d843bb87650f2208a40f282db04d90b2e2198fa0858b4e846a742b981aa3bf477d874c853f0b6c2198afc84f71b843d6426d876a0dd400241cb829e1e8a0b8c2470be648040b8846c8373160498441ab8c7a0534225417b8b0209b40dc41278caa0a9487f8f4c813b17e404e409f9dfe1d943b185611c32027c30b409d842a3b0412f834b06923cf204dc5f91b0e4dc4757408590a2026c042814f01360244053809d0396029c03584630136024404e836f17a6021409f83cf210605ea04ec127010b026c048806b08c6029c04e836f035635b413d906f091e02b4042427b8122029c0e541ab8136029c048809d039606ac035809b20de123c0f4c4e103d106ae053806b08c6026c048809d06de34fc01b80ff01321d7443280b70396027404d80a700d6118c048836f179e2f4c0bd408580d60214881417b9df241bc25082b8813b026c231913108ea15940d5809d016e139c08a8d7918b600dc33b8fb51a9e1b74370885b0281045605b8865086d02760d5806b08c611d42b2828d05aa026c0bd8d79006e027408a8d74813b0274035417b813606ac035846308ea15948b2828d05aa44c4270827b053e00bc04987631c321444247841702f64914147429f88c60c749d1427b89c2118c23a8565226209ec14f802f1f6a1b84234429f98c200dc42f41ab813601ac898846322ca31646b68dd9016e00dc22d8bd3051a0b540488f9b012605943ae8ddd1ff209840d582c507d20a7a162c01901ba3cdc15cc4a905950a7e09b8135089a3c920d5c46322ca2f4c20b84a1095217d416881090c9505ee2f6911709a9027637080851f69026e035809b027e05ec04e904b181a3d1c91e84a1095206ac05b81451ada31640f5829e835701ac606848f1c520bbc2d081ab1dba0fc20d5c13f00d648f410e8581057205440d542b99f260d740a886a4813b05ec04d806b08c6029c64c809d079d05ee04d812788c64ce41d291650649026e035846305720b148258c0d094212a404d80b726d2049c273817b17b62f5c6a08d790bea0b4427f839120f235d21c8c5ff0dc219643c183eb0446353c1588d3082f7026c9b480b7072205ec630439180d6026c05b904b26d2049c19092c110123034250848f08c6159c2ba85170dca05ec62e839118a5049e6b6817b18b1026e0358c0d09521284714904b08c60bbc04d8bdb17ae35046bc85f50b560b446ba84df09fa1b8432c85b10f06088c698409b80d6303425084a91c52118c04d8bef17e60b2a04dc0a700d6412c60684a109520bbc9b48463078e0f340aa83d50bda378c7ff809b09fa049a1eac3f51a8602c41fc8d511b361b944e543cd981a38a484185a108c612a42508be305950c7662e8b6116ba0c721e3c06b2096303425084a905de38a42c085ff273e20442b083c700a20f340aa83d51f2a484436143d59c52118c16a8bb505950f36035904b181a128425482ef273e20246ee88110ac21b8422d8e290b02123c0258463014e420c91e821d1bfa0d7430a8261176a177c1f143c798a23e5432c8eb1043a1a7462942ef80d638a42318d7317a62f3c69f85f50b560b446b784fd0b621bfc6978edd1a9a0fd41778f1b07ca208a162c06b1932327c16280b701aa21043c28ddb0ede20248998c311df241bc740848f192e15d42d08c9a858b01ac15c8c99014e027621881cb192e327c5b58c8f1df241bc1ea8581091e326c1ae821d044602741e68c8c8573118c89893391862459416280b701aa0ae2162d33916da01ac1e38463058a326c2f68fff09aa13ec27e87ab082d0b1699c8c9908b6325c8988c3100a2327c9cf88091bba47e46fe816504c20b141f4d24502c50b1623185f9058a3b3a1e7c36f132d0e96231933922ca265a1c8c5ed04ba0da4858436f9d0215bc0688476864b49143bc431d8bda1352165c5f506de0b42162ce4f00c10af60aa8f46851f3a446a890f71af909e61668d5883ff))) (q (q (ReplayFast.packedGroup 6 0x8c001809f217235dc6ec80b7242234d45f58be7012235ec317822f0eca1d741bc87c91bba0984735816506a608846a98f8d029a0b6c00c80f90ade12948b48f45135d03e66a98d7102c61ba49858134813f000c9088d3517ca2fa45f58be70046014403880370122029c0688d45217603fc0f28d7f1aee376405b8379237a098413182670eca1d743b087a91bba1d64735807502ca05b408980f904421e2c3e78f8d0e261ef400c801b01fa35ec13686591aa60cf48da84c1069227246b8853d216e053c04f40fda42247fc0b89201207e16847d38780815701ac6af407d8006008c0388091014e102c035833f086603446a280ff01fa3f6c4d98d7b048634d2001c07d051a1dfc001845d0046024404680a70156358c5e9833f1ab2484485c8d2f1ada37647e480b71ade18bc117875d06f2377493e82611cd6137c0b28136815701f422e802300a200dc053814f21b640ec3ae8ddd1102098405590b9020a045a08cc4e1091e4c9436e81ca822f486c7fa8fc90dde3fa469585810c860d240c2824b1a9104167fb90228157008c22e90db0eba377444082610ec6386401b814f00a240ec0b2807d00060234055811509c2020c93e939f1ad502ae08080ab217235e2080d0b91ae902ae011845d21b61d746ee888104c200dc0a78051207605943b3807d00060244370865301560d4c0af80b7116a1212055c1631ddd020e1a9828e80fb000c3138023014e01f40418d271a8e34fc3d790db1a861d743b190b91bba38646a086d70846063c69c408388ba2084011407d800648442a3802300a200dc04888270ffe053c7ec81f10866045a001c0a70122008c038800301a201862b7847c8007018403e828d0efe189c2b790b900062f2c6b38d2d1aca0e9c6a5822b05b63fd411e847b1ad640345ac4003a17215bc030807d00460144053833f010645a48ff85811a66050405b81051aa21bac11582db00061d943ae810f0f221f8c7a88005095e01cc21240838ade0a343bf86271aba2f0c6ad8d2b074e352411582db1fea08f4324900d1cce2d646b0407d8046029c908824f1ace0cfc6ae406188ba008c028803704a201840c9921100fa484401180a722ca42e42238083067e35947b58dd904c202dc1bc81051029020e0118d5b1bb24b3c7b580b7069209844018d4880fb008c0388091014e2ecc5d78d3d01a234ec2b784330d6202aa030c023006e0144128845d00e20244053806101a2349c2b790bb045e1ac417a8d471a820de40d18dd904c234e43cb80b680c3008c22e80611a5a42e41178d6506f2376413080b70d0e352c0d18d6a80c3008c01b808d014e0cfc91880611a5634c42b79165010612946ec82311eba02dc0ac8d2880c3008c053833f24620234011862f0eba49f426f845d1bba39ac117837904c21f8c0288037014e15bc8b28083088e356c42687970a7614cc6a4842905b618b41568afe804700dc046802318ae021462f807d18ba0184627822f020231542c48e7b18b204e485541018bc20ffc01b90b918b6020c62c91551dfd020e2b784a522d216040e24061804601849088c5480c3008c0428c5f00fa31742f08c5700c2016c22b8b5d014e102c0788c592462216405b8083102d03c611b81fd006e053c81181070b0202dc8a385dd05de3fb203ec02318ae01845b08b5d00fa31642b783a70576314c078876b0ebe43543758c550b5e313a078c07d18b215bc5ae806116c20e9c6298de704c238ec7f48ff5058e313a03ec06100b60ffc01b808d21b61d743b08ddd1bb6379c1308e3b1fd23fd42f98c4f030a160415c824b016e4c1c6294061810a317c04880a718a205ac4348c550ed60c943af90db18b1008e0118ef900d601846b480891df201ac6af8d4501ee1d746ee906b0eca1f243c880ff036601f46bd81010b1234d40228203224a35fc75682d71aa60534078410180d6357c811811880fb3be40358d4504ce098407f8be517d200dc05390b90be6062c6bb861f0c3a34d4429816d048e1b746a9814d05b60724210838280c3008c77c806b006e029c0448061178a2f246ab8d3d0d7a359c0c590b90f3e34b2030cef9006e01842908d3b00fa0a62030cef902d601846a181ab020201141018d471d5a1e620d5c16b1a8600dc0468589215608bc81187ed0273123c2b781c480c305ac02d845d1df200dc04890b91a823f3c08085f30c3e187410e82470dba44b44298d390eca1d7405b814d05b61f246ee903b0706379c0b2833b04c201849918138822f2f2469e86bd1acd0406695816b1a4d02260678207011220f49314023850a16040428101022e008c11681ab17ce35146af8beb1ae203fc2b781b304c217cc71d8fef06fe34d46bf83ef0c36354c1fa900d05b60aba0d5c581010a045c1168023053205ac5d88bb51a7e15bc0d58fb7091e351c7e790b91fde0b9c6a086d30a4a0fbc385861b1a7215f480692a4853300dc0488d591a7615bc43480ff0ed61d7c04c870d029a46546a4422da046436c6af8fcb1a75008e08b80850b0200dc011902300f714846af4023822e160401b80910232209c3ff816b1762350c0118bb5091e127c2538fb700f642ac78086f10c7a3f0c3cd4023806e160408b81190122209c0b58d4317621ffc2b7808d0046071410e822f098a1e6c02282030b4e165c7728f3b1ca218c20e2c5e1012a) (ReplayFast.packedGroup 6 0x323c1358117193d01b604481b9193d000e0c581370bc2117403690b9000606640288001030a023464c8c93025e1dcc6fe8e6b04c205941a98113192101b60428001193a062c2f090b903320144000801507fa326470b80b6802b06140008c928007000c22f818b010a00040538015188230d42f0826b0caa01b461f856d106612f4068804f0d624abc8ce406d8002061461c83fd0316021462085e108ba023427084410f6a2064424818f18850056001818b030a02140008015198232a42f080e90caa16d47c28141197900560c58015026e03a40d740158006117c1bd841f0316021400085b51f0a2b44888801f004201b400a8ccf09c203843b5880b19aa1b842b3813881c3116c0008b7717ca1a8c0288e6b226637f40b2816f02da322c13081cf0b7a20c43dc8317062a0d3c76d40158b6a117c21584af1f0a0ff40288001011a11742f08015195e138409784410ee620648cc863309d6150200ac5e10b6a3e14351803507fa014420f8001011a3ddc13586550aee027c3b587710eda138427184e510161f643d4875916ea12647b685870b061fc43f9882f10fa45d48bb82f3039a46bc15380750e1e0054306872f01c2145a001c18b010a00040c880030b6a06ac6208c3b186a11742f0865504d618e4425877310d106ae0c880030b6a062c04281ab0002331c0748caa8357064400185b508ae0b4c3f287e90fb21dcc0d78de704d606aa0c8c0012252062c0c28085014e330461c8ca9197206b435a8e071946139c270876b190e32f441b856d2676034417a8fc31969000e000912900060004894818b006a07143aa87d7036616042eb81dd032210cc03c41918fae06cc0428001198e33246558653032107160428ddd038a10cc0c580850002029c0e48cb119aa196406889ce836700d400080f9036632aa0e4cddd1eee06ba0e2c001198e3ddc65541918bc21f5c3d2826b0322027c39482a68007000462181c51012062c00080a7093215d40018c3e838b00040428c41267a30d20d9c085000200d407c8cc719923ddc7469308835f000464741ab8002021462082cb198d06660008c308323000401a8191081e10cc64a41919eee1dc4403876b106e15dc27080350002103428285030aa649d414d874719a23324230856d0911063e270845f08ba1c2c10285670b6a06642a0418b800204d464d4185826a000464d81372172178422e8001024613840c5845f193e194c3858567030a1fdc3fd918d0a81062e09185e10002023464a920b193e0616404883526120dd42ba418192e6399c4b74135810a000409a90b91931053623a85a31f8105060008cc318721c2c04f4135829a050409a8001014e323c1358181031e02dc33e8c9e830304d4000814d0282327c0008c91191e140432b870b0e8a21fc405877921ed05c61f2816b8cae48b20a6c0010ace327a0a3c0830432142c0c887350515020e1a7820f010505060008c9c827312642874135826a04de0008085193904d6324823d0be63fd4349931708ba000409a84e1026e1bbc10c8261004a064409c8b6d193e207495f870b0ace32540b28545239a447209cc001193e02dc2b3867c826f04d4313823d1fea192485c847b0d26140400080a70d9e0464381832102fa0e5c64f870b1cb2283209ad0b90247000464c41198d9e0d2438141178bc20c7208acea525e9044e27083fd0bc2414c878410583021ad207ec38f079503e6219841081e31adc2af40af88ba1a84057409f80a209ac8ce409388ce0b8a041c02b03ae0a2a03ec4e1248d00de62c8c610846314a001c0d12175000604280930006117c000921100fa00dc04880a701060dbc3ff814f21b642e43ae876300c6377470c87fd1eee350c04f8d4681071174001845f24b2496c85c92b10aca03c46ba8d6f18ba053c86d8f9b022a1d743b181651bba3864910808281e3000c22f925b242203c46b68d2f1ae6316438587b081e3053c86d875d0ec6377470c809f1af2318469b84e1022a3fe48fc81af04c205941a982c4813f0db49cf8d308127000c000921100fa35ec69a8d7f215a1d8c70c92591ae242e40a7939f1aed00060008d5f00fa35ec00192591ae2371c85c8d7680471b846bf400180fa000c22f80370122027c000813f029e18f498887790ffe08e41a4884708f209c413982b30c320eb41d982e11019000604f807d217200046ae8d751ade13849ca85671af9000604f807d2172117401b85e101261d843ed80231ab600046b68f6d0b0216240448d3118b601440784023806e024c3b18e190eba1d94424809f05be008c07c84931ab103e601b80930eba219405b876510921d9c2f0845d000602340978d730346194c3858d4d0c6a0bbc2da8ad28047027c03e90b910da008a04fd259000500065ec8bd51aea00046a0407d800601f407c845f006e029c95890b90aca15bc04f8d5b1ac2356432f84e10cee3ed40918d490dba02dc324818e81f3117c6af92b1013f480c314903e80fb000c03e92b1217215942b78d770b1635c203ec00308be0dec95890b90aca15bc03e92490a8e137c9ca8d2e80fb000c95885652492137c9ca8d6d1ae62f3c0a38d3f21ae3fd462c859f0b26376473f80b680f71e540398aa8804700dc03d40038006008c0428d6880470214001807d0156115c5f38beb217235dc01191ff207e102408c8d708047)) (q (ReplayFast.packedGroup 6 0x20e6a38d37035a3182036c04f004e008c00a8003019a09dc85d847d0aca01b404483fd0816034c2f080a30a1a20d43eb93090105034e0018c5d1ace35f44d58433016e152c98283f081470ff42f085890a1a313c69687d7059502262708003019a11f42b2845d011a028c2c08e29011235746b08d5724fa1bec40480b70b724c146a440a381a6000c06d85e10145036e06685010dc21ba46b08d55260a4c62051c003019a028c7bc8d608147194c05140d3800603347bc8d5c8147023496c8689106901b66988d751af2178437086530e423de46ad404f80da000c280804f1a8e024e066807c809f01b43bf90b9000641e401180150126033469d8bb518a2350427085670be60e8c027859f0b2602dc40e8edd1a7a34e421985d48127140403ec479088e092403e83270c42028c2c8819c80db01b4146808500061404053824921de17cc1d18edd0c42167c08c8703043219b498e80250036051a041cf6d1ac101f61d1859f049217cc310832702320862036c02304d6117405b806d064240743b5876f0fb2206403e828d2172005404280030a02029c12485f3074618840378c610b02000c83c8d61006a03e46b5406f8be6117c383842d09760da2036c28d2172000c83c8027004600540428501014e34c46ad8c5b0a9210cc6b2845f0e0e10b412485f3249212ec31086cd09fd013e6288d410cfe351a013c003009244e404280a704823b440c680271dba0e7c027843f09be13840368405268e000c042913904823b440138edd014e01241cf804f087e137c270806d080a0f6c1ee818d2422008c00a8501088e08441fc802b027a2e7406e8d751a9e15ec374849915ba0fac6a0406d827e063410a929b1dce111c19d812b069e1c545ce8d751a82353c7698d78809f000c7688085227209040538049004e0e7c76e813f031a4844011845d002a1404046806d042a177c027826b00561b2c1fe849925d901b6013818d00063b441208049227202140538261009e08640968082809f000c7688085227209040538049004e0e7c76e92110046005428085df00560ff402783d51af9013e22e808d0f6e1ecc3b588351bfa01446288c530eea3182015c7691a75009e0018ed1027e06341209139014e4c7c90880490046117400a80850a0202dc1b884e7004e0584036844d005607d4069919f009e3b9c130829d27260c2c1ee806f01260354070404f809e029c00191391da201b42268447027e090498f833b068e0e3c1c5839707b2136414881c32196059408585d10ac60d346bc40d385624844013813f031a034c06f80f11dce0d1c1c781c30382036c14040f1816e029c130829d01e9038688580f08057029c001808522723b442808015004648441b880b709ce058403682b1027e063412080491dae0e3c7738261053a038401580d301be03d6885864101e335d46ad8d410aee316a070c00304823b4428080a7010a0054011913924220dc405b84e7004e058476b838f1dce098498f806d05ca3c041cd83a9031a01240de8447027e117402781d71bfa0a2c3b5830b07ba202c037867b0b9611d41a6856524ba3582036c18d048203f478a402797862d845da857717c5008e0428003004e34d403680ab07fa023424c80231af6096c2d190b9029a187c6bb86250aca177c22d84e10dba4252011c08500da02ac00180271a6a44e424c83fd011a029c0708581217235dc22d84e104823b440c680231d5604fc81785df25d9038603680ab1eda1f5c6ee87df0ac2021400a8c5f0006009c69a91391a8a0144768813f0046163421c843f1bfa14541498614804f021400a8c5f00da02ac01a83fd00a22fa45f28003011a009c6a280cd0476028c09f849901c235ec92086ed0b121f743f08d530e0a4c1405b84e71f2206c406a816902ce1b6c9bf875101ea1efc0c382d881c342ec7fa85f31aee160431084e10dba1632013c08500da02ac00180e11af609242f990b90c3e18846bb85810dba1384245858d004e354a070c08500da02ac92082230b121f7c2b08f951afd01b60428003009601b47008d4480db0214001804b1e6e123c20d858117ce2fac83c8ec31f1a35ec69a822305da35dc1ae8d7e802b0214001918f002a01b41248d7a80db000c00a8f47027e43ec8c7808500863ebc9ce80030582000c1248d751afa195c385856721ee078c3a2401580063c2400a85811c5201b4044c3fd07fe355a036c003002a160471490fb010a0234036845d0112356c2c485e71a6102262c08e2921f6463c10e85e1208a20d497a880909c23d1c09f80cb1ac2162469b8043234a351c93d82c480db000c00a85811c52021405585890bce34d200ac00321f63c2404280031e8e04fc8c7821d00da00541ff8d65098635aa036cf47027e463c10e8d771afe121c32c80431a890056001918f043a023422e85e1002a13848229071106a4c240218d46802b1174001918f043a032c0468d7900861b849848d41214e20ec27387c7016e0af46a783991db234c2001c015000600040368c9926ea000c0009063192a04d40428c9d1936323c0828003026a02140008c9d191e09ac64d8c9f0ca61b848318c9500b615b423085e10932145425c8581191a0114101808902ca44743b5843d03b1022627c80f080db138422d83fd000604d40428001011a326c64e85e10a1a1edc41a884300da) (ReplayFast.packedGroup 6 0x2dc9ab87428067004401485e100560ff402d804108b600cc6aa806d0642013a036c0290022195402d856f005601049ab808918c203946b54033802247040ad8f47010500a6019802b00b601042978011010a029c6a28beb1afe2f9c69a82230ade00a40ad91c30c623ebc76e8245003617ec62f817d064240bc0f28a76805300440428d450cb2088c6a983e50c060b6c371883b00521f1c24783852142050a019c05b0082004404285ff009247041fa8d450ade00cc0b2832123fa42843078e99237d00ce00880851afe016c02091c11aa60f941138ed100b6010429780a7006500ae05780ab00b6010400885ff209601b469591c1005634ec7a39357027e02a2057c0ab00b6010489c904b1a5502ae02d80410162016c020806d2096064c02080110bfe02ac7a3877b0082016c8258d3a8157010402d904b027e056c0ab8d3b0153010400885ff04d600ac78480b70c9e355a036c05b0082412c055406b802216241fe808d2152123c3088e2d20d9016e02d80410a5e004404285ff0006024c69f8d730bc21954135870b1eb2027c425806b18b21dcc6b1918f1e8e44748e4832102aa0fe46a68f1b07ca2c8c8f58af280d73c2462c405b80b6010489c852f002202142ff80031a5e024c6b9870b0ca64d6c13b8d591ac616242198b2d16662a1c389405b80820324070404f816e050c7de4041802217fc00080410146013c09b806b035e09ac32a8c95193e016c3858117015e210c0b288371d661dd436a406b8002323c1908011000209ac32a8c95193e016c38580ae809f496405140418006000464b813724ca15bc29780110002178403686530e1649648b28c31192a44a4223919d04c23dac646804f192601ac21980a90f260104648404f80023dac646856f010a129402786d31e6e2c0400d82db23263242037c3fd08b602347d8840f0a62473a036c001193d013e2b78419094a0cbc20b84dd065a3932019c15702fa147a008c06d00de00cc027904b01be0374078826b01b631545e18f770ee21ea415f8d610022352206dc0f300da01bc2b780df01ba42e49588d6501b62f1c62b82bf04923f5428d83571fbd03ce078806d00de00cc027856f01be0374434876b0eda1f143ac8dff16ba2d8412485f3057e3f543108c531fbe1b7463082db043e04fc22140f180da03c4066806f0ade412c06f80dd0efe31445da8d3b0e7e09242f98d412562187c69e8fdf00d6055c36b40f180c201ba027c06f0ade11f4037856f00da021406e8033019a351439f82490be62fac0c982bf0c42354c0278e67043e0b6c55c8abf1afe1cac55d406f81ba01b4911806f01c3000c62c40df81ba488c036406f80de024e00180851ae101be06e806d000601bc0498d3e80df00cc2a4828d014e000c31380dd00da09242f990ef17a641e485c861f1ab218842c9859f0866358c40e806e81bb000c6b7925901ba350c06f80e1010a35ec036826b18ba032c7a390fb230a04fc15b8d7481c3037c042806d1b7e31dc13580cb1e8e43ec8c2813f1b7a443c69140df9ace037c06e8d4281bf00cc036904b010a357421985491af503760018d6f00da02c6066806080db000464d806d0147000c0008c9680db04dc92c8001192a42e40008c990002327c0369265014642e48ff838d0002021401981930e16192473392dd016230c206dc3130602046c35940b18002324c14f8c90814701b4932856f217211d42238b7b0332000464c80b703d63242036d0b9026e01b40008c8f1922326464f8033043e09ac0018001192e11741f286570be6471c886832127323252036c085000232740018001192e323c0369259192901b60018001192e0e3405b80d504d61bf42b78b6d00da32648e5813f0d8e14a2036c00100061cfc64b404fa01a4b7438040338066151c042804f009244e405380a30482063498f806d0ade46fc05880d31d563b5c2d38fe51fda0bac07982fb080a4a6a069c18d25aa40ba058c6710bf63ea2051c04f000647046b74089841a01e622f837a80db000c6b7406b8eda1f9c02d84570866109c87985b5095e00d43b5876d0fb21d6481a8079021e01b2027c0010a8e326a019d0b9000232340198d3320f2000c697806b1a6a349c027845d0ade09ac6958d31189e00d47bb876b0eda4ac43ec87590fce34b41c382d321e610cc08785b5095e181c036c4d703ba123c20985d6809f15bc065847c806734cc00184971a5d009e9118824804713dc36882d0802b0e7c813400d8e162aa2001c04f01120404044806d009e009c0118015000600cc0068c4f1a623ddc07484610ada1dac2da88371f0a020c9848d2d0b02122471484330ef50036019808900da009c0118015035a088c62d846101064bd441a8ddd0ff600348328bff10b900ce044806d004e008c00a80030efe2ed46a08d2701060bb401981ef1a7500ce2b68461002a314401980510046178422e83fd0b12203c41a88390ab61f6c25e80f91a790226036804f004e008c00a800309c202242c08e29014602c469385891a7502c622e808d0ef641dc2bb8c4e814701b4027802700460054051408980da013c0138023002a0224051cc5d1a8634cc02881e5016208d432b8d7c8113008c2f084e10a5e01b4013845d002a021404680830dc21c2c2b38653261220d43fd927d208a003431a83fd030234ec69e85b5085d)))) (q (q (q (ReplayFast.packedGroup 6 0x194c2f080ff0415020e23284ca80ff3cd407b406fa17200a60369329016201bc16a8bb100fe00a4082406f81624dec041828d06060c14145806f023e02c433a871b0e16195c5a1856701124b5497f40b180da0c0c33a871b01622f5c5f7856f0cea19ac182830305f20c1c3bf8bcf17ce2efc385865703362c741f28bb921da1bfc91286e1169d02c6232856f0aca0c0c33a871b0cde3a8c23c80c117ae0b545f782f9060e046c1678bcf17ce2dac270870b0cae440c4ff80eb160101f6232807d01f5029632b932c80fb11842b3846501c1014602889fe80b72aa4552871d154d012e1e18014809302dc5cf8d3a802b012407480150bda012c174846305a213ec27e884f222e0384008806d03fe02ac99c802b0a7e03ea025c3a3002a080400a846300960cac9a0404b802a4d047308049802a17b412e85092162382436e858100b6012c024405b802a097485886f91c12118c2f682d1222e0ba49908e7f0af207e2025c01504ba4232024c011014a03e200ac0f3002a0334324882920b2006c12a85f304320e5c10a82730a0e1b3c859843b00f9005600a8edd0be643bc02580490056092407480930c3e167c2c98547201a207402d80ab01ba0b6c2198ab6802b02c400a40a5816e139c069401581aa004412480150be600ac313873f02fa11ec31092bd0036029429180e101f6195c29c40158162035401582490c4e005402d40d581260afc00840d3826e02da058c5f3009209241d185810162086419d81b1016d02c62f982490c421b741d185810092006c052813f016e139c2c6405b81d2087c055404b8492463c07e4049a0f203e200ac04900290106010817b1e15001e0208007007b48440554007800e3b74020803d26b600aa01ec041009603a400180fd0066079499d88390eee1e3c01e404181f2000c07e80070066189c24c805b015644e47b7802b01d2054494886610866137c27080dd01c2117c2b684bd0081016e07c80330932001c25c86ed00564c14074400780b600cc00380b709ce00ac07c91390156051424c86db0dc203ea02dc033000e140401580cd2631001e02d86550066000c05880fd01f201b40558093016e012c7148f8d0446079404784e70b020bb4003907108b20382058c05b0caa00cc2f080ab04463df202dc6550066000c2f080b101fa02dc01880d509ce484407c8499234604fc024818d01f61b8428a85990b020b5c02d40b1806614040b08ed080670044019802b0202056c0ab80b10066189c07283fd01d202ac05b8227011e42e4070845909d241c42c0824101a63aaa080ced1015602c6058801101cb412c07c40b1806600448b2800301fa117c230856f00560ff42f086550972360c1eb848f086620d485080e5252a0402019c0b10021000e00190fb1e8e04fc8c7821d025a045407d400380e2000c7a3815b01d205047a38071006604fc2f3813505b602aa09ac13501f5050631380428273090c2d18e08826f05142c64135844e1b8c1f287cb25f903b61ae80ed090d04b6070812ba73e03ea000c00121c1048e0008b788243000463f411f80022e2a08cc00119f9044e0008cf882170004674410580022e1a080c00119b103f60008c4481f7000467640f98002338207ac0011a0103ce0008cea81e3000467f40e98002337a072c00119f503860008ce681bf000468140dd8002338a06dc0011a0903260008cf4815f000467940ab8002336a054c00119ed029e0008cf0814700045bf409f80022e4a049c001170102360008b84811300045c4408580022e0a041c001172101be0008b8c80db00045be406b868626c202dc257038101464fe871d13f5013e0008d068067000c8db802b80023372014c0c708f9000e001801180023392001d23718b100060088003009e000462c40118002024c0158033000200a40088003035a014402d8d951b163004601804b05da3e3202dc0510002000c9088d5880a300ac00880e90b6a0004014800300a23e146b6405180a200040018d6280a300442f0802b0caa027c2bb86c5006a0ff47bb876d0fce1d643b587d901d21a8c0288029000602341c390f3086616dc24080fb09661044402858705ba42943fa404f80660004014800321f635b2019c0a3000348c40148001193248c401480851aee00cc0158029002211742f08655209615bc0278d4f02b647047a38c6318e2088c035404fa09600a46ad80330052316c065802b0022089c019802918b64d5c05b83fd04d6178422e85ff011a45846b281431af21dd476986e3106a429c6ee8121223900ce015804f04d6004401480331a9e19547bb87710f52047c0148d78809f02140148d76806700a40428d772382056c01580290022178432a8f7701d206b43b585b5180e301441b87d9209615bc6c68631006a1a7c289402ba17200a46a080330055010674d82d0805700ac0148122805748c40154033816200ae05180031a7e00a400180cd217635b2014c05b008202c4015803f00220ff402d804108b600a42f0856f0066351c329806d064202dc0278fbd252a34e409f88350fae47041dd851280db00a40198d470e16016c2b780110bc200ac01f80410a5e02140ab935709e602248508c5118d234f4247843300de1d3a019c0110052178401583fd00b6010422d85ff011a195413580330e163d6404f8843106e1edc824877509d2) (ReplayFast.packedGroup 6 0x18602981210216001c21880f280ab00ac02a812102160fac11180e9238202aa02ac0ff0055014e85c916500c2118c0798447088a0054090802b01fe0384239837f01f61bf473380e907ea05c2014c0e30699002602980fb025603840798029006e049409086530dc200242f08055043a02ac015921103fa03e428a833f0b024ba406e405581e600a432986e10bc200dc09283c10241014e0798029024a04841b6812b00a615b406f4053a08e037a004c0f3005217840928121006e00bc71882290caa3a9c75487650ec21b843d487910eb2048c0048e9f236a07941518269013e014c0d2800b1c621d943d48655236a07943b08759005e01d41918eb504520a8c13485e10ac218442c2879120923aa437086df0dce1d74753808b07ce04b43e984e30fd649f421a4053805e0c641f387d30f9e028c3c680550221002601480f30caa049409082290bc200dc71887650ac218443ae8ddb10921ea40178ea90dc23a9c09580a3001215c4054818d01d208fc029826124c2084c19d80b709ce052475c40538caa17848e282a5011a18dc3e790b4801303cc092828d024200dc01482290bc219547538e310eca1d746ed80850f52048c017808b01a2100400482a9054a079c13480d700d61d24029811d0f1501ae01b8125024200a40798655045238c43b287a9024606243e0806a811b20ac43b808c80130494090808b005200dc718875d01e60344271927d045219543b287a90bc21584308884900120ef41df82a30c6e45dc08e882c824709940f082a280130344004811d8f7a01aa004c12b01e600a42f08655024a048401b8ea71c621d7404584e324fa08a43b285610c221d843ac88490f5200bc75486e10dce1d9c43d882d0fa2200404683e705e20a541918075001201ac25b87bf09061f34248858e81a303cc092828d024200dc01482290bc219547538e310eba376c042802f1d521b7c37387f30f7e01ae0928121005203cc32a85e11d4e03a403580aa811b19542f08127054a0a8c22a92a680d700a40798655024a048411485e1006e00bc75486df1d4e0a3411f81210a020344035815f059a264a035c11d069201aa042c12105923ee4042808d024608fc1a480d1136104b60178e9f236a07943a9807505461f3c191826907cd04ae01b8125024200a4095814f1d3904ae3b18e190242053c0954029825a1384297810b024a0484014812f02624e5407c40018a0208741298001220104c60978121006e168481f848f02624a3c7e086dd043a06842874131a07e168423a8479099a03442ee85d3056a1aac986412f8aca01f423a412da1720382092c0f3000e0054085411fa4260a1c2fc84651e6e193400b83731e51046e41d8e1921e1045678e83952001042627084590bc2022c1fe803b025e49fc97687670fae02643068414820b0c0418882091ce5026e143806f08c612842549213013a36b42ce809a813b484c14385f908c602740108f2106ca193200fc13d003e05e2080c6591d5103f617e833103d903ae2f880e588ca0b4206ac0c12175034e21982331ea6466a066c68b0dfd013e14385f9037e207a001c0032446013a063c465207e168425484d116a902c62f684650b42187420b84a106d1006e20d836300360a1c87e8f20815b207c27c8555089d00e6114875f106e0264882813f213100de07e846508f203f423284750072317c07e80c1186200dc2b78c58812f03048d2408986c21be408481f8807303f42fc82870072316c04483630fde0d84144805f1e42113c01082471e39022604485f901fa00e462d831f18b2030461880c718a203fc0a780970eca1f242b08c6118ba3e1c21f80ad10ae0cec2778c5306922b0405b40ad8bf203f401c8c5b063e316404480c11862031c62880ff029e025c3ae8ddb032d02262fc80fd050e00e462d8c61063e31642328e7d017a005c010816502ea086c78e80b7073a09f419d821d18ba314404482171861022627380fd02ee2d845ae814f024a1e1c3c285610f921d8c7ca84ef0d5a16046298131189d00e607e84650a5e00e402c8354807303f40608c3101120634627803900423c840638c510a5e02c405b84e9019a31748ad875d0fee1f5462b8453015a16b2066c28708ca0332058c3b901623162066c3650fdd02c607e80c11862031c62880ff011206346278039012a1d743fb84e100423c840b287d5103e315c38484530a8a159c630408981fa17e4143821b0676030461880c718a203fc04483b90692316462981530a5a3182044c0b709d203f42fc828704360cec0608c31018e314407f8ac080b30a1c73e80bd0042019489090fd02fd00de01b90b918b601642708c5d18c2159c902903e806f03f40638c5118aa03dc3b18e190eca158407f8c610cae4bd462e90b918c2189c28080fd08ca316c26580370e16077a02cc0fd018230c402c808918b1016663080b118aa03f40638c51018230c462d84590e1603fc32a85e101fa11945b08b5d2422313c85687650ac2212430886350b0216d420b857f0956128c79d8058816303f40638c51018230c407f865518b611642f083fd0076196c75487650eba15844248b53209202dc6278c610dc6045c9738c528113318462d80b101123142058c4e10a02178404580fd08ca031c63086530e16159c422802100d2315c9058809273e00dc13a82cc8113)) (q (ReplayFast.packedGroup 6 0x126487285d5029e035c76e802c809301ac7d087dd1c321f5c3f1840b0146012404080b708a6076c944409f8ace0352035c005013d01660308019018e0844035403f8e162c32003c03f000d000602c800081cb03940004049807e0122056c0ad0001013e02780008207045400040fba34e000204bc097000103e601f8e6c81eb060c00040f38a860002078d001000103be1b9800081db06dc00040eba4da0002074c03f0bed0386790800081bf39a400040dd807e206a06dc5690001035e01f8d3881ab00fc6a340d1a6f60002067c46b0001032e89e80008193417400040c79e560002062cf0d000103062e28000817f05e400040bda46e000205dcdf9000102e601f91c8816b207c00040b390ae0002058c0bb000102be05f800080cf019c000406580ca0002055c471000102a601f8d42814f00fc6d040a3807e350204fc03f1a75027601f8da4813700fc69f4099807e3512049c27f000102361438000810f00fc1fa4085807e0fda041c2830001020601f8d3c80fb00fc1044075818a000202ec05d000101b601f8d2680d702f4000406981720002031cdd1000101860ba800080a702cc000404d816a0002022c0c100010066237800080271194000400b80d20002002c03f0002011401b8053004e03040028c9f191e00642c092110b4210c44288c8d1936325c64c8013091e047a002c001004e0304022803700a61194026800522ca325a002d211000200fc01380c1008a00dc0298c9d0032160464d8c9f261220e43c78759191e19540188b6b16da32340f282230352001400580ed034e3264087856d05da16542034053a1724844000846508ea15948b2804d0032160402980ff00c235bc6ba8d33029e436c27081e5038e0fcc8a740618002014c07f846508ea15948b2804d012200642c08e3100061d942b0879100c235e46b98d3709c207940e391e70009018601f800108ca459400c85811f2a35c404e811e80a7000401f846508ea15948b2804d003216046a38d271a8634fc0a783c8809b168400c401b807e0bf44ec40198032214400d40299e3a000200dc001007e105c2528019003638a404d401b8002006420b84a50836005c85c801b01610066000803f0032105c25284a1095236b40378ef9020a031c12390108033000420b846508ea13342ee8001007e106c00b846500c202fc20b84a5095211d440690b90106133401384a1003237a46d68e2900de3be408683fb020a174c01481d5041200ec029804d04be040a030c001082e119423a90b9010613342ee8001007e105c2528465095211d440684cd1b5a38a477c810d07f6174c1a680291a8e0edc6aa825f0ca20daa029c001008e02fc78c804d8c4604cc3ce8678808f000405991b2805b00fc6474029882e13342ee803f0002105c2528e2902be058c09f84650952203435585b50ada13342b284a1091e106c0168de91b5a01bc77c81dd07f64e1408680291a8e35e41d7821d07263c64800905704c2137c02382a3009a453c3be8dc2809b00fc6594047807e351c3d387a50ebe1fec04c8cd324a23352022c001008e0174062906f21f2133c0404043807e34ec07f8c92808335742198d66807f13c4000403d8992000201dc2ff02e500e69b18000803f000427c817507b2007c71e4033880600cc59c8725166900ce38f8731166d00ae1ef860b00561cec3998b188057182c58d87411695009e7028000802b000427e80ea802303540004009801200048d0800100de0ec423784ed0ad63aec2fe85fb1cde3cb40ae800109da11bc2b58ebb00de0ec42fe85fb06b20aac37a4009886221446b640078bd20002001c22904dd000685c8009000603842708007024207cc0004007800e000c00080e101ba4da401f8015006e10cc24c80fb10c6042a004c02b01f1001e433800180660004008400380660042000c0e10056000c07c800909c2001c0908027029e022c01f8499019e496c02a845100021462013c0070242053c00480cf09c2009c02281fb1bd6021c0878041043a01349aa4027829e126405586f70215001e021800880070384015803901f20024270803b0242032c7a38055027e49742cd88110f9200f400381131db2009c0578399000500f600480db0b12179c064403b8932053c085810901e500e6070802b01f20054090849900a500ae0708033002200ac01c800900c6037201cc5c301ba00ae0198011007600e4247803d03d2048499c802a807b123c029848f024238a407d8581002a042c009803c80ab159403e8476807700ec0928120807700ec908808b006602ac00880f30216138411785ba807700ec901405389c2440c026c56701f500ee01980470012004201cc03320de00e400480f1082e303479b858102420134053903f0232178411790ad0eca1584308865301e900e68378033082e30348a58565024200dc01885a1002203ec13d810a806710c40798033012601b42b78419209612940558121082e160481f85a50b2a042c79d85e1045e42b429280ef0ec900ce01c803301f2496406e803b0866499401b403b802a06540904033886203e401c8501007604840798033021500ee92c856f01ba498c19f8036807303e4015805300aa42e4030810b08620ff407080f30bc20bdc05b856f09e603cc070806d012600ec01c884301f6068c08b80e904c2056431885fb0f2d) (ReplayFast.packedGroup 6 0x140118d5f007701fc3a5402b81be0c0417c8027002a1bcc37c8039008a0014011802b1b2e33346db8fdb1b7100e602b91ef019500ae32b8673008e026c32b8027000a00e43b287a90546098401580c1217211fc01d4047804e010602280068073037c99b912d027e041413c403183ba00c41308033004e011401180391af619640038e231a6900e601c8027008a001c0528d328073009c0228005002a1b742f0800701fe06d408040338012008a018c01900360ce4011800901be008c00a802706be004c17e8033101a199c2e48031008a001c06584bd0aca001401180390007037c6b78d591a5e35c42c480028073032c25780ff012a1d743fb80391af601dc6ba403981fe02543ae87f70eca158400a86dd0cb24bd475e80f3013d00ce06f8005002a49a42e9401b804601c40e881d301be0c441848305000a0c3c00a801b048e0e5433492691e321a2c4e3401b81be00541848305000a0c3c06d929b24d203344e340198662006c0388022802b0064051801b010e005419880dd0152008c03d8070803300cc0138037003200d40228005002600540ee800701fe022c75f875d0ec21d640238d571e7e01041a6804d10a200e2026c0132172132a020c0051aae17442e790b91ab6482c2ef80e50c3a156402085e11abd011e0198019004e00dc0228007006a03fc00a81dd046642e46b28567007b13849aa403381be009c01b8019006a0114002801503ba001c07f8d630466356200cc013002a002c019834d10ce132c05f80188067173c067402b81be358c2198d5880530c2417d8070802b0054023802b0ada0054023834d0026013a00ad0b9002a02040434015802a021c01980e1004200a2019c023001200cc32c86571af500ce01187190036011c02d80d1006607b401e807300a10056013805300ea011c030804d010a016c07c83d1004e014c06e80a9014600cc85c817f015e1fbc00a85dd0132024c73840af8012001432c86570082219c6bd408580c20134023808500e600ca042c04d01f20ccc013805300a2021414b8008810b27a44f5871d13d90136013804d0aa20d92030c0f90666011c030808500e602bc30487370e662cba057c0f9066602140398b2901f20ccc0428073164e1cc407c832906660214013805315fe2bd418d8ae10172039c0614085810a27e44fb873113e902160428a010e7a27f2042c7370e6627ea030c047017a037c1e880f906660374002808500c21c5c25684dc810b136c2ab817e80f7063411f80ba809f00e4265404781a2009c02385d700261aec2b684c700aa032c03d801b010e02141a085c9068e3bc2023c027000a004c2e580cf0d7615b402a807b0036021c04280f906820d1c02380af1de2008492f804e80bf03bc02f80ae80fb009c01b8867006901ee0138037002615b426984c70996032c01a807d018e0324391807b166503264fe8b3100e62a9a063c73905421cb4557407d804e00dc06380c90d0a1c7c03e40c9960e1c7c58440c7960a27bc0398a948033038c00c8714810b0cd4042409b81be03fc04d40bd8c560f12059c0df0cc619b437f40b181be04fc09440a386020c3404240938976032a02bc5c1019d015601c80b4809f172405185b30bad00e61b28e4f016500b607f802c800f00140038c928003000441f400d80aa439a003c007001a325421990b90012327464c80130996153c64f4007801a325400480391936013c1dc8f69000e3232027c0391936003464a84330012325c64f86590dc2013c646802d2599013e85c804e8073003464a8433217217b464c845300ae002409c808d191a01b49b785b51831003685c80090126151c64681e5019e219c64e92b11932004c01c84cb193e1c2c32b800d167a2ccc2e6840d1691024e4338c9b217232640048c9d08b219542f080cf0b6a024c64683d7106a1fec3934093993a033c2e085c70196326c85c8c9916da002403784bb097e03d492c8c910bc2195464b811b1e4d001e075800680c7019c049806281530be4181808480fb27c40398a9680eb004c02e8037016101c6038807c806f01d401b405d80ba00da051d22b03d90226044883e813f002c93b4099866a03f2000c4450001020e2ed883e803f007c733406d8156192a011c0bd006d006600c80228093023478940478106458a014c029071203c2016c02d1936088c646401d87a60cc40424009813e011401a806b005a002406b804902a6435406487630146386421180d4801300d403c80130012011c00e809a808f00d4036809f002611d42b2806b008a162c0164009806a027c06785b500161f5404c806b008a00b404580a90bc2011c05b8009020e1164036c0c90145002605b80a90bc201ac1fe809b01aa194c00480a309d21164385868e801314bc0044047806a002c3ea809901521784023809f006a002c3ea809900d60114016808b07fa04fc0ac90d5013603243ae90450145011e04f806f006a032c06785c706921704022802d00f201ac09d80c700a6011c75980d9013603d424c90ab00d9031e01a809f019e1704022802d00d64984423806d043a031c2c48e7b0135041686e805308fd031e03c806f0ade16a204fd2170069016602c8710810317cc3414035806a012606f809a806b01ac04f852f010210cc01a8048813f02040358fe1005a0044051403580d600d4270809f00d6))) (q (q (ReplayFast.packedGroup 5 0x2c00d863a8017037c00590b9002a000c04388671cce05ac6b8400b81be42e4001801500260fe41958fa71cc2009c043803700d600d4053800b0106008401f809c803b006401380370012001404880428037000c009883f015a015200cc027008200da001c003047e037c00c8003002a007434b801a803b037c00a801900060ac4066801d01d601bc0dd801f016619a431d80cf019612fc0ea80f48043005473380bf1c79007606f801900060054349801b85621bfa00cd0b901be009c01b80150de61be400d80350006168c12c861f0bde428c037800506ee012c36e814d0aca18ec35384cd098e40441be848d132e3fc40ee8019003a00bc7da84e109ce1abc01d8d1e803b009c00380368033009c02580150de61be400d80370032001a00dc0790055006606f800304b205342d1861f0bde009c01b806f000a0ddc00a86f9009618ec35384cd098e40441be89971ab2037c86a875d0fc635c46b1809b01a5000e00c80b500050066001807d011a037c3548019004e01140378003004602ac00a801d107e017c0328067004242bc17d801b0112057a010c5ed00da1be441f806f0b7e0d9a00ec0df0032009c02280050006008c00a9269049a008400e8029215e0094295835b0c7e174a012c0df072e03140af402181be000c00a824d000a49a400c85d9004218fc1d0860480430f841d583970091006e354831500e20f4c1f04019802a00641ca8027008a000c0558103011a02d4012802100be02c200cc027008a000c024834901be265a001c027006e006400a8e7300061bcc37c801b005600d200dc019003600b401c90b91ce6000c00a86f30df22aa40138045000a001c023870b1a6a357c7ed8030808f009c0228007000a356c01d802b1ac900e60168003002a1be437980191ce6195c0138045000a001c6af803b006300ac6b4402d804e006400d8e730006005437986f9005600d40f28045000a42e40038d351a5a34c469580ff048e1c2c2198ad4800742e40048027008a001400a86dd000e00b40018ebf0eca1d843b185610fb6386401892c91aea053c72040319af6357c9208d34805701bc01c401f81be1a3400a401b81be009c00a8e671c7a02fc022800b006a1b249a58337003e006400d83ab132e0f8200dc0151c7a0c2473380bf0d520c2c18182fb004202ea00cc0150032399c71e80bf06120bec038805c8033006c19c82f9060207740118019002a00c437986f9007200d418082f9002a1bcc37c8039004600ac023802701a215940228005000e195c026804381ee010c75f404d802a1b743b287630f5238648ea80ff016e1b6415140479ad2009c0228023000e) (ReplayFast.packedGroup 3 0x35ca00ec0031afd006e0018d7c8033000c0228565267620ec70c814b016e01646bc400f81be000c1fe8d731afe35f469b84e108b249ec0f2800f033d005600180051ac1002e068856d00260152004cd550007037c01380150dba000c00c80910016006c002803701d2002407b83e50ec6353470c87791c81006e001800b004e00dc00490b903ed002e06f8019004e00dc00a80030016002485c801b1a9e089400e87650f52004c19587030d16398401785dd025e077433b82a909be195c41f8d768037002c00c8027006e005400486dd09c2159c07f8e1c8017037c85c8d6d01be0054001801306561c0c3458e610cba)) (q (ReplayFast.packedGroup 2 0x37c04784e9001a35bc69792931ae1002e06f808f1ab235746958d5b1abe139c2f08f9f03ca088c22c8789119a1fe2001c0150066000c06f8d73000603fc85c8d79025e00f2004c00301aa000c85c8d7901be000c011800901a2002c00a800f000e15942c58d72801f012c07d800f0036007406f80030032) (ReplayFast.packedGroup 1 0x1be00cc0048013000a008c0018007008a012c1228097002200040508edd00c6005c05b80ed00d20bfc0b280710016003c0068d6c801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28730 : (runProg 6 (evenMask 217) (s28730,get4 s28730 0) p28730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h38 h74 h80 h85 h102 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1030 116),Z5054,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6378,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2754⟩,⟨⟨(R Z189 u100 100),Z3891,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u85 Z1187 85),Z5233,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2076 57),Z6895,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z544 91),(R Z4384 u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),(R Z5649 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,(R Z7162 u128 128),Z2329,Z2329⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z774 u80 80),Z4704,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1524,(R (R Z6112 u16 16) u80 80),Z1524,Z1524⟩,⟨Z2541,Z7502,Z2541,Z2541⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,Z5088,Z1107,Z1107⟩,⟨Z1773,Z6577,Z1773,Z1773⟩,(R (R Z2803 u102 102) u120 120)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4096,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1219,Z5401,Z1219,Z1219⟩,⟨(R u108 Z2145 108),Z6948,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z634,Z4464,Z634,Z634⟩,⟨(R u27 Z1399 27),Z5751,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z7365,Z2368,Z2368⟩,Z3267⟩,⟨⟨Z898,(R Z4765 u8 8),Z898,Z898⟩,⟨Z1541,Z6254,Z1541,Z1541⟩,⟨(R u116 Z2579 116),Z7673,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1127 85),Z5113,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6729,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2847⟩,⟨⟨(R u104 Z383 104),Z4188,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1252 u120 120),Z5443,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2211,Z6999,Z2211,Z2211⟩,(R u57 Z3110 57)⟩,⟨⟨(R u10 Z676 10),Z4552,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1470,(R Z5848 u120 120),Z1470,Z1470⟩,⟨Z2403,(R (R Z7429 u16 16) u80 80),Z2403,Z2403⟩,Z3283⟩,⟨⟨Z934,(R (R Z4839 u8 8) u100 100),Z934,Z934⟩,⟨(R u27 Z1564 27),(R (R Z6311 u16 16) u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2623 116),(R Z7841 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R Z5174 u120 120),Z1148,Z1148⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u10 Z460 10),Z4308,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1346,(R Z5490 u120 120),Z1346,Z1346⟩,⟨(R u37 Z2278 37),(R (R Z7072 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3172⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4620,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1507,(R (R Z5972 u16 16) u80 80),Z1507,Z1507⟩,⟨Z2433,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2433,Z2433⟩,Z3375⟩,⟨⟨Z995,(R (R Z4890 u8 8) u120 120),Z995,Z995⟩,⟨Z1606,(R (R Z6339 u16 16) u80 80),Z1606,Z1606⟩,(R u37 Z2703 37),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1036,(R Z5069 u120 120),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6398 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2766⟩,⟨⟨(R Z193 u100 100),(R Z4016 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1194,Z5315,Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z6926,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z555 91),(R Z4408 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R Z5716 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,(R (R Z7293 u16 16) u80 80),Z2342,Z2342⟩,Z3211⟩,⟨⟨(R Z852 u21 21),(R Z4720 u120 120),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1528,Z6146,Z1528,Z1528⟩,⟨Z2560,Z7522,Z2560,Z2560⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1111,Z5093,Z1111,Z1111⟩,⟨Z1791,(R Z6670 u128 128),Z1791,Z1791⟩,Z2810⟩,⟨⟨(R Z322 u8 8),Z4120,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1227 u8 8),(R Z5414 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2157 108),Z6972,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z644,(R Z4500 u120 120),Z644,Z644⟩,⟨(R u91 Z1421 91),(R Z5772 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2379 u102 102),(R (R Z7400 u16 16) u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3271⟩,⟨⟨Z906,(R Z4777 u8 8),Z906,Z906⟩,⟨Z1545,(R (R Z6294 u16 16) u80 80),Z1545,Z1545⟩,⟨(R u116 Z2583 116),Z7691,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1131 85),Z5135,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1898 101),(R (R Z6764 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2854 u120 120)⟩,⟨⟨Z391,(R Z4240 u120 120),Z391,Z391⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5452,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2256 108),(R Z7008 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z680,(R Z4568 u100 100),Z680,Z680⟩,⟨(R u85 Z1481 85),(R Z5859 u120 120),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2409,(R (R Z7434 u16 16) u80 80),Z2409,Z2409⟩,Z3317⟩,⟨⟨(R u27 Z941 27),(R Z4848 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1571 27),(R (R Z6315 u16 16) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2646,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1157,Z5185,Z1157,Z1157⟩,⟨(R u101 Z1996 101),Z6820,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u10 Z472 10),Z4324,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1355,(R Z5504 u120 120),Z1355,Z1355⟩,⟨(R u37 Z2291 37),(R (R Z7079 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3178⟩,⟨⟨Z738,Z4652,Z738,Z738⟩,⟨Z1511,(R Z6026 u128 128),Z1511,Z1511⟩,⟨(R u108 Z2462 108),(R (R Z7459 u16 16) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3382⟩,⟨⟨Z1010,Z4976,Z1010,Z1010⟩,⟨(R Z1631 u16 16),(R (R Z6343 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u37 Z2714 37),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3747,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1083 85),Z5074,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1735 u38 38),Z6457,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2776 u38 38)⟩,⟨⟨Z247,(R (R Z4036 u8 8) u120 120),Z247,Z247⟩,⟨Z1203,Z5325,Z1203,Z1203⟩,⟨Z2122,(R (R Z6935 u16 16) u80 80),Z2122,Z2122⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z567 10),Z4424,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1391 91),Z5735,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2351 u38 38),(R (R Z7298 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3257⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4752 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1533,(R Z6166 u128 128),Z1533,Z1533⟩,⟨(R Z2567 u52 52),Z7529,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3792,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1115,Z5099,Z1115,Z1115⟩,⟨(R Z1815 u100 100),(R (R Z6716 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2816⟩,⟨⟨Z332,Z4164,Z332,Z332⟩,⟨Z1233,Z5428,Z1233,Z1233⟩,⟨Z2181,Z6980,Z2181,Z2181⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z656,Z4520,Z656,Z656⟩,⟨(R u91 Z1425 91),(R (R Z5784 u100 100) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2383,(R (R Z7406 u16 16) u80 80),Z2383,Z2383⟩,Z3275⟩,⟨⟨Z922,(R Z4801 u8 8),Z922,Z922⟩,⟨Z1549,(R (R Z6302 u16 16) u80 80),Z1549,Z1549⟩,⟨Z2587,Z7738,Z2587,Z2587⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1135,(R Z5144 u120 120),Z1135,Z1135⟩,⟨Z1958,(R (R Z6781 u16 16) u80 80),Z1958,Z1958⟩,Z2858⟩,⟨⟨(R Z400 u80 80),Z4264,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5469 u100 100) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2265 108),(R Z7030 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u10 Z690 10),(R Z4584 u100 100),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u85 Z1493 85),Z5872,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2418,(R (R Z7441 u16 16) u80 80),Z2418,Z2418⟩,Z3327⟩,⟨⟨(R u91 Z964 91),(R (R Z4866 u8 8) u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1585 91),(R (R Z6327 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2688 116),Z3615⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u85 Z1175 85),Z5190,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2000 101),Z6843,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 Z481 10),Z4344,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1365 27),Z5508,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2310 101),Z7089,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3192⟩,⟨⟨Z761,Z4668,Z761,Z761⟩,⟨Z1515,Z6064,Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R (R Z7477 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3388⟩,⟨⟨(R Z1014 u52 52),Z5010,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1654 u128 128),(R (R (R Z6347 u16 16) u80 80) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u101 Z2734 101),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5081,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6497,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2788⟩,⟨⟨(R Z272 u38 38),Z4060,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1210,Z5372,Z1210,Z1210⟩,⟨(R u10 Z2135 10),(R (R Z6941 u16 16) u80 80),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 Z611 108),Z4444,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1395 27),(R Z5747 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2358,(R (R Z7305 u16 16) u80 80),Z2358,Z2358⟩,(R Z3262 u128 128)⟩,⟨⟨Z890,(R Z4759 u8 8),Z890,Z890⟩,⟨Z1537,(R (R Z6235 u16 16) u80 80),Z1537,Z1537⟩,⟨Z2573,Z7633,Z2573,Z2573⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1123 85),Z5104,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1879 37),Z6721,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2829⟩,⟨⟨(R Z348 u69 69),Z4177,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1244,Z5436,Z1244,Z1244⟩,⟨(R u108 Z2197 108),Z6992,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R Z668 u69 69),Z4536,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1429 91),(R Z5788 u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,(R (R Z7423 u16 16) u80 80),Z2392,Z2392⟩,Z3279⟩,⟨⟨Z930,(R (R Z4809 u8 8) u120 120),Z930,Z930⟩,⟨Z1553,(R (R Z6306 u16 16) u80 80),Z1553,Z1553⟩,⟨(R Z2616 u52 52),Z7785,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3840,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1139,Z5163,Z1139,Z1139⟩,⟨(R u37 Z1972 37),(R (R Z6787 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2874⟩,⟨⟨(R u65 Z443 65),Z4288,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u10 Z1321 10),Z5474,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z7059,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z707,Z4604,Z707,Z707⟩,⟨Z1502,Z5965,Z1502,Z1502⟩,⟨Z2429,(R (R Z7447 u16 16) u80 80),Z2429,Z2429⟩,Z3353⟩,⟨⟨(R u91 Z980 91),(R Z4875 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1592 91),(R (R Z6331 u16 16) u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 (R Z2697 u100 100) 116),Z3633⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3881,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1181,Z5211,Z1181,Z1181⟩,⟨(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120),Z6854,(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u27 Z518 27),Z4364,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z5596,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),Z7115,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3202⟩,⟨⟨Z770,Z4684,Z770,Z770⟩,⟨Z1519,Z6105,Z1519,Z1519⟩,⟨(R u121 Z2516 121),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3417⟩,⟨⟨Z1026,Z5040,Z1026,Z1026⟩,⟨(R (R Z1658 u80 80) u128 128),Z6362,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u101 (R u85 Z2742 85) 101),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1031 116),Z5058,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6380,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2758⟩,⟨⟨(R Z190 u100 100),(R Z3934 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u85 Z1188 85),Z5305,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2086,(R Z6900 u128 128),Z2086,Z2086⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z546 91),Z4388,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1383 91),Z5661,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2330,(R Z7166 u128 128),Z2330,Z2330⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z775 u80 80),Z4708,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1525,Z6113,Z1525,Z1525⟩,⟨Z2547,Z7509,Z2547,Z2547⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z5089,Z1108,Z1108⟩,⟨Z1786,(R Z6597 u128 128),Z1786,Z1786⟩,(R Z2804 u102 102)⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4108 u120 120),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R Z1224 u8 8),Z5402,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2148,Z6949,Z2148,Z2148⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z640,Z4468,Z640,Z640⟩,⟨(R u27 Z1400 27),Z5752,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,Z7367,Z2371,Z2371⟩,Z3268⟩,⟨⟨Z901,(R Z4766 u8 8),Z901,Z901⟩,⟨Z1542,Z6256,Z1542,Z1542⟩,⟨(R u116 Z2580 116),Z7675,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1128 85),Z5114,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1894 101),(R Z6730 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2850⟩,⟨⟨Z385,Z4204,Z385,Z385⟩,⟨(R Z1253 u120 120),Z5445,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2250 108),(R Z7000 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z677 10),(R Z4556 u100 100),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1472 u21 21),(R Z5849 u120 120),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2404,(R (R Z7431 u16 16) u80 80),Z2404,Z2404⟩,Z3284⟩,⟨⟨Z935,(R Z4842 u8 8),Z935,Z935⟩,⟨(R u27 Z1565 27),(R (R Z6312 u16 16) u80 80),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2626 116),(R Z7842 u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z5175,Z1154,Z1154⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6801,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u10 Z463 10),Z4312,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1348,Z5492,Z1348,Z1348⟩,⟨(R u37 Z2281 37),(R (R Z7073 u16 16) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3173⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4636 u120 120),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1508,Z5974,Z1508,Z1508⟩,⟨Z2434,(R (R Z7455 u16 16) u80 80),Z2434,Z2434⟩,Z3376⟩,⟨⟨Z1000,(R Z4892 u8 8),Z1000,Z1000⟩,⟨Z1615,(R (R Z6340 u16 16) u80 80),Z1615,Z1615⟩,(R u37 Z2706 37),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3743,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1070 85),Z5071,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1712,(R Z6400 u128 128),Z1712,Z1712⟩,Z2768⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4024 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1199,Z5318,Z1199,Z1199⟩,⟨(R u121 Z2106 121),Z6930,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z558 91),Z4412,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z5723,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,(R (R Z7295 u16 16) u80 80),Z2345,Z2345⟩,Z3219⟩,⟨⟨(R u65 Z859 65),Z4724,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1529,Z6150,Z1529,Z1529⟩,⟨(R Z2563 u52 52),Z7525,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3477⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1112,Z5094,Z1112,Z1112⟩,⟨(R Z1812 u100 100),(R Z6688 u128 128),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2811⟩,⟨⟨(R Z323 u8 8),Z4140,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1229,Z5415,Z1229,Z1229⟩,⟨Z2160,Z6973,Z2160,Z2160⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z647,Z4508,Z647,Z647⟩,⟨(R u91 Z1422 91),(R Z5773 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2380 u102 102),(R (R Z7401 u16 16) u80 80),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3272⟩,⟨⟨Z908,(R Z4781 u8 8),Z908,Z908⟩,⟨Z1546,(R (R Z6295 u16 16) u80 80),Z1546,Z1546⟩,⟨Z2584,Z7695,Z2584,Z2584⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,Z5136,Z1132,Z1132⟩,⟨(R u101 Z1899 101),Z6770,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2855 u120 120)⟩,⟨⟨(R u104 Z392 104),Z4248,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5453,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2259 108),Z7024,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z681,(R Z4572 u100 100),Z681,Z681⟩,⟨(R u85 Z1482 85),(R Z5869 u120 120),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2411,(R (R Z7435 u16 16) u80 80),Z2411,Z2411⟩,Z3319⟩,⟨⟨(R u27 Z945 27),(R Z4857 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1572 27),(R (R Z6316 u16 16) u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u116 Z2675 116),Z3604⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,(R Z5187 u120 120),Z1158,Z1158⟩,⟨(R u101 Z1997 101),Z6823,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 Z475 10),Z4328,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1356 u74 74),(R Z5505 u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2299,(R (R Z7080 u16 16) u80 80),Z2299,Z2299⟩,Z3180⟩,⟨⟨Z739,(R Z4660 u120 120),Z739,Z739⟩,⟨Z1512,(R (R Z6042 u16 16) u80 80),Z1512,Z1512⟩,⟨(R u104 Z2463 104),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3384⟩,⟨⟨(R Z1011 u52 52),Z4977,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1634,(R (R Z6344 u16 16) u80 80),Z1634,Z1634⟩,(R Z2722 u21 21),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3749,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5076,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1736,Z6469,Z1736,Z1736⟩,(R Z2777 u38 38)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4040 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1205,Z5326,Z1205,Z1205⟩,⟨(R u10 Z2124 10),(R (R Z6936 u16 16) u80 80),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z579 10),Z4428,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1392 91),Z5736,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2353 u38 38),(R (R Z7301 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3258 u128 128)⟩,⟨⟨Z883,(R Z4753 u8 8),Z883,Z883⟩,⟨Z1534,(R Z6167 u128 128),Z1534,Z1534⟩,⟨(R u116 Z2568 116),(R Z7538 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1117 u21 21),Z5100,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1822,Z6717,Z1822,Z1822⟩,Z2824⟩,⟨⟨Z334,Z4168,Z334,Z334⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨(R Z2193 u44 44),(R Z6981 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3074 u52 52)⟩,⟨⟨Z660,Z4524,Z660,Z660⟩,⟨(R u91 Z1426 91),(R (R Z5785 u100 100) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2386,(R (R Z7408 u16 16) u80 80),Z2386,Z2386⟩,Z3276⟩,⟨⟨Z924,(R (R Z4803 u8 8) u100 100),Z924,Z924⟩,⟨Z1550,(R (R Z6303 u16 16) u80 80),Z1550,Z1550⟩,⟨Z2592,Z7739,Z2592,Z2592⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1136,Z5145,Z1136,Z1136⟩,⟨(R u37 Z1969 37),(R (R Z6782 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2861⟩,⟨⟨Z406,Z4272,Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5471 u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2268 108),(R Z7035 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z691,(R Z4588 u100 100),Z691,Z691⟩,⟨Z1496,(R (R Z5894 u16 16) u80 80),Z1496,Z1496⟩,⟨Z2420,(R (R Z7442 u16 16) u80 80),Z2420,Z2420⟩,Z3341⟩,⟨⟨(R u91 Z967 91),(R (R Z4867 u8 8) u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1586 91),(R (R Z6328 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R u116 (R Z2694 u100 100) 116) u120 120),Z3616⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,⟨(R u85 Z1176 85),Z5191,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 Z2046 104),Z6850,(R u104 Z2046 104),(R u104 Z2046 104)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 Z482 10),Z4348,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u27 Z1371 27),Z5540,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2311 101),Z7092,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3193⟩,⟨⟨Z764,Z4671,Z764,Z764⟩,⟨Z1516,Z6066,Z1516,Z1516⟩,⟨(R u57 Z2493 57),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3390⟩,⟨⟨Z1018,Z5011,Z1018,Z1018⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z6348 u16 16) u80 80) u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u101 (R u85 Z2736 85) 101),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5084 u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6509,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2797⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,⟨Z1212,Z5383,Z1212,Z1212⟩,⟨(R u10 Z2137 10),(R (R Z6943 u16 16) u80 80),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4448,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u27 Z1396 27),(R Z5748 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2359,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2359,Z2359⟩,Z3263⟩,⟨⟨Z894,(R Z4761 u8 8),Z894,Z894⟩,⟨Z1538,(R (R Z6236 u16 16) u80 80),Z1538,Z1538⟩,⟨Z2574,Z7640,Z2574,Z2574⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3814,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1124 85),Z5110,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1880 37),Z6722,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2830⟩,⟨⟨(R Z349 u69 69),Z4179,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1249 u120 120),(R Z5439 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2198 108),Z6995,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R Z669 u69 69),(R Z4540 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,(R Z5812 u120 120),Z1447,Z1447⟩,⟨Z2395,(R (R Z7424 u16 16) u80 80),Z2395,Z2395⟩,Z3280⟩,⟨⟨Z931,(R Z4810 u8 8),Z931,Z931⟩,⟨(R u27 Z1554 27),(R (R Z6307 u16 16) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2618 u52 52),(R Z7786 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z5165,Z1140,Z1140⟩,⟨(R u37 Z1973 37),(R (R Z6788 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2881 u52 52)⟩,⟨⟨(R u65 Z447 65),Z4292,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u10 Z1324 10),Z5478,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z7068 u16 16) u80 80),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3155⟩,⟨⟨Z717,(R Z4608 u120 120),Z717,Z717⟩,⟨Z1503,(R (R Z5969 u16 16) u80 80),Z1503,Z1503⟩,⟨Z2430,(R (R Z7448 u16 16) u80 80),Z2430,Z2430⟩,Z3359⟩,⟨⟨Z985,(R Z4876 u8 8),Z985,Z985⟩,⟨(R u91 Z1596 91),(R (R Z6332 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R u116 (R Z2698 u100 100) 116) u120 120),Z3635⟩⟩,⟨⟨⟨Z172,Z3882,Z172,Z172⟩,⟨Z1183,Z5213,Z1183,Z1183⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u120 120),Z6869,(R (R u104 (R Z2061 u102 102) 104) u120 120),(R (R u104 (R Z2061 u102 102) 104) u120 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u27 Z522 27),Z4368,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),Z5606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z7140,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3203⟩,⟨⟨(R Z771 u80 80),Z4688,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1520,(R (R Z6109 u16 16) u80 80),Z1520,Z1520⟩,⟨(R u121 Z2519 121),(R (R Z7486 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3420⟩,⟨⟨Z1027,(R Z5051 u120 120),Z1027,Z1027⟩,⟨Z1659,Z6364,Z1659,Z1659⟩,(R u101 (R u85 Z2745 85) 101),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1033 116),Z5065,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6382,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2760⟩,⟨⟨(R Z191 u100 100),(R Z3992 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1189 85),(R Z5308 u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2093 121),(R (R Z6917 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z550 91),Z4396,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),(R (R Z5713 u100 100) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2335,Z7170,Z2335,Z2335⟩,(R Z3208 u128 128)⟩,⟨⟨Z830,(R Z4712 u120 120),Z830,Z830⟩,⟨Z1526,Z6125,Z1526,Z1526⟩,⟨Z2548,Z7512,Z2548,Z2548⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,Z5090,Z1109,Z1109⟩,⟨Z1787,Z6654,Z1787,Z1787⟩,(R (R Z2805 u102 102) u120 120)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4112,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1225 u8 8),(R Z5412 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2154 108),Z6956,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z642,Z4472,Z642,Z642⟩,⟨(R u27 Z1402 27),(R (R Z5757 u100 100) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2376 u102 102),(R Z7369 u128 128),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3269⟩,⟨⟨Z904,(R Z4773 u8 8),Z904,Z904⟩,⟨Z1543,Z6276,Z1543,Z1543⟩,⟨(R u116 Z2581 116),Z7676,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3822,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1129 85),Z5129,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1895 101),(R (R Z6733 u16 16) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2852⟩,⟨⟨(R u104 Z386 104),Z4212,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1254,(R Z5450 u120 120),Z1254,Z1254⟩,⟨(R u108 Z2253 108),Z7003,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z678 10),(R Z4560 u100 100),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1473 u21 21),Z5850,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2406,(R (R Z7432 u16 16) u80 80),Z2406,Z2406⟩,Z3288⟩,⟨⟨Z936,(R Z4846 u8 8),Z936,Z936⟩,⟨(R u27 Z1566 27),(R (R Z6313 u16 16) u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2627 116),Z3599⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,Z5176,Z1155,Z1155⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z6805 u128 128),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 Z469 10),Z4316,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1351,Z5500,Z1351,Z1351⟩,⟨(R u37 Z2284 37),(R (R Z7076 u16 16) u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3174⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨Z1509,Z5985,Z1509,Z1509⟩,⟨Z2435,(R (R Z7456 u16 16) u80 80),Z2435,Z2435⟩,Z3378⟩,⟨⟨Z1001,(R Z4893 u8 8),Z1001,Z1001⟩,⟨Z1621,(R (R Z6341 u16 16) u80 80),Z1621,Z1621⟩,(R u37 Z2708 37),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3745,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1077 85),Z5072,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1726,Z6449,Z1726,Z1726⟩,Z2771⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4028 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1201,(R Z5323 u120 120),Z1201,Z1201⟩,⟨Z2112,(R (R Z6932 u16 16) u80 80),Z2112,Z2112⟩,(R u121 Z2974 121)⟩,⟨⟨Z560,Z4416,Z560,Z560⟩,⟨(R u91 Z1389 91),Z5724,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,(R (R Z7296 u16 16) u80 80),Z2348,Z2348⟩,Z3233⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4728,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1530,Z6162,Z1530,Z1530⟩,⟨(R Z2564 u52 52),Z7526,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3483⟩⟩,⟨⟨⟨Z35,Z3786,Z35,Z35⟩,⟨Z1113,Z5095,Z1113,Z1113⟩,⟨(R Z1813 u100 100),(R Z6710 u128 128),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2813⟩,⟨⟨(R Z324 u8 8),Z4148,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1230,Z5416,Z1230,Z1230⟩,⟨(R Z2168 u74 74),Z6976,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z650,Z4512,Z650,Z650⟩,⟨(R u91 Z1423 91),(R (R Z5775 u100 100) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2381 u102 102),(R (R Z7402 u16 16) u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3273⟩,⟨⟨Z909,(R Z4782 u8 8),Z909,Z909⟩,⟨Z1547,(R (R Z6296 u16 16) u80 80),Z1547,Z1547⟩,⟨Z2585,(R Z7696 u128 128),Z2585,Z2585⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1133,Z5137,Z1133,Z1133⟩,⟨(R u101 Z1901 101),(R Z6778 u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2856 u120 120)⟩,⟨⟨(R u104 Z395 104),Z4255,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5460 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2261 108),Z7025,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z688 10),(R (R Z4576 u100 100) u120 120),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1483,(R Z5870 u120 120),Z1483,Z1483⟩,⟨Z2414,(R (R Z7438 u16 16) u80 80),Z2414,Z2414⟩,Z3321⟩,⟨⟨(R u27 Z951 27),(R (R Z4862 u8 8) u100 100),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u91 Z1580 91),(R (R Z6325 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2677 116),Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z5188 u120 120),Z1167,Z1167⟩,⟨(R u101 Z1998 101),Z6824,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u10 Z478 10),(R Z4332 u100 100),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1357 u74 74),Z5506,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2304 101),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3181⟩,⟨⟨Z742,Z4664,Z742,Z742⟩,⟨Z1513,(R (R Z6044 u16 16) u80 80),Z1513,Z1513⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z7474 u16 16) u80 80),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3385⟩,⟨⟨(R Z1012 u52 52),Z4978,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1643,(R (R (R Z6345 u16 16) u80 80) u128 128),Z1643,Z1643⟩,(R u101 Z2729 101),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5077,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1737 u38 38),Z6494,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2778 u38 38)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4044 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1206,(R Z5369 u120 120),Z1206,Z1206⟩,⟨(R u10 Z2126 10),(R (R Z6937 u16 16) u80 80),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4432 u100 100),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1393 91),Z5737,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2354 u38 38),(R (R Z7302 u16 16) u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3259 u128 128)⟩,⟨⟨Z884,(R Z4754 u8 8),Z884,Z884⟩,⟨Z1535,(R (R Z6233 u16 16) u80 80),Z1535,Z1535⟩,⟨(R u116 Z2570 116),Z7552,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u21 21),Z5101,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6719,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,Z2827⟩,⟨⟨Z335,(R Z4175 u120 120),Z335,Z335⟩,⟨Z1239,Z5432,Z1239,Z1239⟩,⟨(R Z2194 u44 44),Z6982,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z665 u69 69),Z4528,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1427 91),(R Z5786 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,(R (R Z7409 u16 16) u80 80),Z2388,Z2388⟩,Z3277⟩,⟨⟨Z927,(R Z4804 u8 8),Z927,Z927⟩,⟨Z1551,(R (R Z6304 u16 16) u80 80),Z1551,Z1551⟩,⟨Z2594,Z7756,Z2594,Z2594⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3837,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,(R (R Z5153 u100 100) u120 120),Z1137,Z1137⟩,⟨(R u37 Z1970 37),(R (R Z6783 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2863⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4276 u100 100),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5472 u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7036 u128 128),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z705,Z4592,Z705,Z705⟩,⟨Z1500,Z5910,Z1500,Z1500⟩,⟨Z2424,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2424,Z2424⟩,Z3351⟩,⟨⟨(R u91 Z971 91),(R (R Z4872 u8 8) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1590 91),(R (R Z6329 u16 16) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R u116 Z2695 116) u120 120),Z3620⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3879,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1177 85),Z5192,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120),Z6851,(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z484 10),(R Z4356 u120 120),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1372 27),(R Z5568 u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2313 101),Z7093,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3194⟩,⟨⟨Z765,Z4672,Z765,Z765⟩,⟨Z1517,Z6081,Z1517,Z1517⟩,⟨(R u57 Z2497 57),(R (R Z7480 u16 16) u80 80),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3413⟩,⟨⟨(R u116 Z1019 116),(R Z5038 u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6353,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u101 Z2738 101),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5085,Z1095,Z1095⟩,⟨(R Z1762 u100 100),Z6534,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨(R Z294 u69 69),Z4080,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1214,Z5388,Z1214,Z1214⟩,⟨(R Z2138 u44 44),(R (R Z6944 u16 16) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z618,(R Z4456 u120 120),Z618,Z618⟩,⟨(R u27 Z1397 27),(R Z5749 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2365,Z7343,Z2365,Z2365⟩,Z3265⟩,⟨⟨Z895,(R Z4762 u8 8),Z895,Z895⟩,⟨Z1539,Z6237,Z1539,Z1539⟩,⟨Z2577,Z7643,Z2577,Z2577⟩,Z3528⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3816,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 Z1125 85),(R Z5111 u120 120),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1883 37),Z6725,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2831⟩,⟨⟨(R Z350 u69 69),Z4180,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1250 u120 120),Z5441,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2201 108),Z6996,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3105⟩,⟨⟨(R Z670 u69 69),Z4544,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1468 u21 21),(R Z5813 u120 120),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2398,(R (R Z7425 u16 16) u80 80),Z2398,Z2398⟩,Z3281⟩,⟨⟨Z932,(R Z4811 u8 8),Z932,Z932⟩,⟨(R u27 Z1558 27),(R (R Z6309 u16 16) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2619 u52 52),Z7788,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,Z5170,Z1141,Z1141⟩,⟨(R u37 Z1974 37),(R (R Z6790 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z450 65),(R Z4300 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1329,Z5479,Z1329,Z1329⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z7070 u16 16) u80 80),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3158⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4612,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1504,(R (R Z5970 u16 16) u80 80),Z1504,Z1504⟩,⟨Z2431,(R (R Z7450 u16 16) u80 80),Z2431,Z2431⟩,Z3372⟩,⟨⟨Z989,(R Z4882 u8 8),Z989,Z989⟩,⟨(R u91 Z1597 91),(R (R Z6337 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R u116 (R Z2699 u100 100) 116) u120 120),Z3637⟩⟩,⟨⟨⟨Z178,Z3883,Z178,Z178⟩,⟨Z1184,(R Z5218 u120 120),Z1184,Z1184⟩,⟨(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120),(R Z6873 u128 128),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u27 Z531 27),Z4372,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),(R Z5616 u100 100),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),Z7160,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3204⟩,⟨⟨(R Z772 u80 80),Z4692,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1521,(R (R Z6110 u16 16) u80 80),Z1521,Z1521⟩,⟨(R u121 Z2525 121),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3434⟩,⟨⟨(R u116 Z1028 116),(R Z5052 u120 120),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6365,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u101 (R u85 Z2746 85) 101),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 Z1034 116),Z5066,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6384,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2764⟩,⟨⟨(R Z192 u100 100),(R (R Z4012 u8 8) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u85 Z1190 85),Z5312,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2096 121),Z6922,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z554 91),Z4400,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),(R Z5715 u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,(R Z7171 u128 128),Z2341,Z2341⟩,(R Z3210 u128 128)⟩,⟨⟨(R u1 Z833 1),(R Z4716 u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1527,Z6130,Z1527,Z1527⟩,⟨Z2558,Z7519,Z2558,Z2558⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,Z5091,Z1110,Z1110⟩,⟨Z1788,Z6666,Z1788,Z1788⟩,Z2806⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,⟨(R Z1226 u8 8),(R Z5413 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2155 108),(R Z6958 u128 128),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z643,Z4480,Z643,Z643⟩,⟨(R u27 Z1403 27),(R Z5771 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2377 u102 102),(R (R Z7399 u16 16) u80 80),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3270⟩,⟨⟨Z905,(R Z4776 u8 8),Z905,Z905⟩,⟨Z1544,(R (R Z6293 u16 16) u80 80),Z1544,Z1544⟩,⟨(R u116 Z2582 116),Z7688,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1130 85),(R Z5134 u120 120),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1896 101),(R Z6747 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u104 Z389 104),Z4220,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5451,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2255 108),Z7007,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z679,(R Z4564 u100 100),Z679,Z679⟩,⟨(R u85 Z1475 85),Z5851,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2408,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2408,Z2408⟩,Z3290⟩,⟨⟨(R u27 Z938 27),(R Z4847 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u27 Z1570 27),(R (R Z6314 u16 16) u80 80),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2630 116),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1156,Z5177,Z1156,Z1156⟩,⟨(R u101 Z1995 101),Z6819,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u10 Z471 10),Z4320,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1354 u74 74),(R Z5503 u120 120),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2285 37),(R (R Z7077 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3175⟩,⟨⟨Z735,Z4648,Z735,Z735⟩,⟨Z1510,Z5993,Z1510,Z1510⟩,⟨Z2438,(R (R Z7458 u16 16) u80 80),Z2438,Z2438⟩,Z3380⟩,⟨⟨Z1006,(R (R Z4899 u8 8) u120 120),Z1006,Z1006⟩,⟨(R Z1629 u16 16),(R (R Z6342 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u37 Z2712 37),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3746,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1079 85),Z5073,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1734 u38 38),Z6454,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2774 u38 38)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4035 u8 8) u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1202,Z5324,Z1202,Z1202⟩,⟨Z2117,(R (R Z6934 u16 16) u80 80),Z2117,Z2117⟩,(R u121 Z2975 121)⟩,⟨⟨Z565,Z4420,Z565,Z565⟩,⟨(R u91 Z1390 91),(R Z5734 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2350 u38 38),(R (R Z7297 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3234⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4732,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1532,(R Z6165 u128 128),Z1532,Z1532⟩,⟨(R Z2565 u52 52),Z7528,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z5098 u120 120),Z1114,Z1114⟩,⟨(R Z1814 u100 100),Z6715,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2815⟩,⟨⟨Z326,Z4156,Z326,Z326⟩,⟨Z1232,Z5417,Z1232,Z1232⟩,⟨Z2170,Z6977,Z2170,Z2170⟩,Z3052⟩,⟨⟨Z654,(R Z4516 u100 100),Z654,Z654⟩,⟨(R u91 Z1424 91),(R (R Z5783 u100 100) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R (R Z7405 u16 16) u80 80),Z2382,Z2382⟩,Z3274⟩,⟨⟨Z920,(R Z4783 u8 8),Z920,Z920⟩,⟨Z1548,(R (R Z6301 u16 16) u80 80),Z1548,Z1548⟩,⟨Z2586,Z7735,Z2586,Z2586⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z1134,Z5141,Z1134,Z1134⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z6779 u16 16) u80 80),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u104 Z398 104),Z4256,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5462,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2262 108),Z7029,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z689 10),(R Z4580 u100 100),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u85 Z1487 85),(R Z5871 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2416,(R (R Z7439 u16 16) u80 80),Z2416,Z2416⟩,Z3322⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1584 91),(R (R Z6326 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2682 116),Z3614⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨(R Z1170 u21 21),(R Z5189 u120 120),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),Z6839,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u10 Z480 10),Z4336,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1358 u74 74),Z5507,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2307 101),Z7085,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3183⟩,⟨⟨Z744,Z4667,Z744,Z744⟩,⟨Z1514,Z6046,Z1514,Z1514⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z7476 u16 16) u80 80),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3386⟩,⟨⟨(R Z1013 u52 52),(R Z5008 u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1653 u80 80),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u101 Z2732 101),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5079,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6496,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R Z2779 u38 38)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4052,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1208,Z5371,Z1208,Z1208⟩,⟨Z2134,(R (R Z6940 u16 16) u80 80),Z2134,Z2134⟩,(R u121 Z2979 121)⟩,⟨⟨(R u108 Z600 108),Z4436,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1394,Z5742,Z1394,Z1394⟩,⟨(R Z2355 u38 38),(R (R Z7304 u16 16) u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3260 u128 128)⟩,⟨⟨Z887,(R (R Z4758 u8 8) u100 100),Z887,Z887⟩,⟨Z1536,(R (R Z6234 u16 16) u80 80),Z1536,Z1536⟩,⟨(R u116 Z2571 116),Z7555,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3509⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3811,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1122 85),Z5103,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6720,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,Z2828⟩,⟨⟨(R Z347 u69 69),(R Z4176 u120 120),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1241,(R Z5433 u100 100),Z1241,Z1241⟩,⟨(R Z2195 u44 44),Z6989,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R Z666 u69 69),Z4532,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1428 91),(R Z5787 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2389,Z2389⟩,Z3278⟩,⟨⟨Z929,(R Z4807 u8 8),Z929,Z929⟩,⟨Z1552,(R (R Z6305 u16 16) u80 80),Z1552,Z1552⟩,⟨Z2606,Z7757,Z2606,Z2606⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3839,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,Z5162,Z1138,Z1138⟩,⟨(R u37 Z1971 37),(R (R Z6784 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2868⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4280,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1307,Z5473,Z1307,Z1307⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z7053 u16 16) u80 80),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z706,Z4596,Z706,Z706⟩,⟨Z1501,Z5954,Z1501,Z1501⟩,⟨Z2427,(R (R Z7444 u16 16) u80 80),Z2427,Z2427⟩,Z3352⟩,⟨⟨(R u91 Z979 91),(R Z4874 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1591 91),(R (R Z6330 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3632⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3880,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1178 85),Z5193,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),Z6853,(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z485 10),Z4360,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1377 27),Z5587,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R Z7094 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3201⟩,⟨⟨Z768,(R Z4680 u120 120),Z768,Z768⟩,⟨Z1518,Z6094,Z1518,Z1518⟩,⟨(R u57 Z2499 57),(R (R Z7481 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3415⟩,⟨⟨(R u116 Z1022 116),Z5039,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6357,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u101 Z2740 101),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,Z5086,Z1106,Z1106⟩,⟨Z1765,Z6558,Z1765,Z1765⟩,(R (R Z2802 u102 102) u120 120)⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4084 u100 100),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1216,Z5400,Z1216,Z1216⟩,⟨(R u108 Z2144 108),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z621,Z4460,Z621,Z621⟩,⟨(R u27 Z1398 27),Z5750,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z7357,Z2367,Z2367⟩,Z3266⟩,⟨⟨Z896,(R (R Z4764 u8 8) u120 120),Z896,Z896⟩,⟨Z1540,Z6249,Z1540,Z1540⟩,⟨(R u116 Z2578 116),Z7649,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3531⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3817,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 Z1126 85),Z5112,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1885 37),Z6726,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2843⟩,⟨⟨(R Z352 u69 69),Z4184,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1251 u120 120),Z5442,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2205 108),Z6998,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,Z4548,Z671,Z671⟩,⟨(R Z1469 u21 21),(R Z5847 u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2401,(R (R Z7428 u16 16) u80 80),Z2401,Z2401⟩,Z3282⟩,⟨⟨Z933,(R (R Z4816 u8 8) u100 100),Z933,Z933⟩,⟨(R u27 Z1560 27),(R (R Z6310 u16 16) u80 80),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2621 116),Z7794,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,Z5171,Z1147,Z1147⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6791 u16 16) u80 80),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z455 u74 74),Z4304,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1344,Z5480,Z1344,Z1344⟩,⟨Z2276,(R (R Z7071 u16 16) u80 80),Z2276,Z2276⟩,Z3166⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4616,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1505,(R (R Z5971 u16 16) u80 80),Z1505,Z1505⟩,⟨Z2432,(R (R Z7451 u16 16) u80 80),Z2432,Z2432⟩,Z3373⟩,⟨⟨Z990,(R Z4888 u8 8),Z990,Z990⟩,⟨(R u91 Z1598 91),(R (R Z6338 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2700,Z3639⟩⟩,⟨⟨⟨Z184,Z3888,Z184,Z184⟩,⟨(R u85 Z1186 85),Z5219,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2067 57),(R (R Z6886 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z541 91),Z4380,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),(R Z5634 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,Z7161,Z2325,Z2325⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z773 u80 80),(R Z4696 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1522,(R (R Z6111 u16 16) u80 80),Z1522,Z1522⟩,⟨Z2537,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2537,Z2537⟩,Z3441⟩,⟨⟨Z1029,(R Z5053 u120 120),Z1029,Z1029⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6377,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2753,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28730 ok28730)
