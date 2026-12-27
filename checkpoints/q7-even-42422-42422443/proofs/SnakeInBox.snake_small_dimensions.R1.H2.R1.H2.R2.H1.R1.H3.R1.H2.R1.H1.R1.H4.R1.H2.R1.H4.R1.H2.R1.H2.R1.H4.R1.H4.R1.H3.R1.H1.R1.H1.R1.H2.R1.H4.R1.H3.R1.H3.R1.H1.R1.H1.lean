import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s43146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525313) (lf 8781713150650979549278) (lf 57349)) (node (lf 1368103) (lf 98965375418420) (lf 1368103) (lf 1368103)) (node (lf 17248559293) (lf 1116978477548830748) (lf 17248559293) (lf 17248559293)) (node (lf 7852630117) (lf 1112519962998456388) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111943) (lf 3309873) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403519221903) (lf 138547794247776) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399305) (lf 864785693971841068) (lf 14027399305) (lf 14027399305)) (node (lf 68726792478765) (lf 8707800026287440527368) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5838675991) (lf 3211625) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 136350717116456) (lf 1564851) (lf 1564851)) (node (lf 64327135043605) (lf 1026926275673751616) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056439) (lf 130855037943876) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730843) (lf 14362894422) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810925) (lf 15301738596) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070875) (lf 12013699092) (lf 14967070875) (lf 14967070875)) (node (lf 70926889361469) (lf 7674728336952530599984) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1138823) (lf 141304291852480) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 1116999922454822970) (lf 3825606697) (lf 3825606697)) (node (lf 11953940565910847266882) (lf 774711502401011752) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131407143526567) (lf 1112511168515915868) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9961593105864873598982) (lf 3326269) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 35737416605737) (lf 138547794247792) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794187) (lf 1144008871808729132) (lf 1794187) (lf 1794187)) (node (lf 1067481769849749676) (lf 120955809267726) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1261021641035644936) (lf 3391859) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543129) (lf 105564793733166) (lf 4362543129) (lf 4362543129)) (node (lf 134705007206549) (lf 8486529204579442917448) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 140752253354076) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966579355) (lf 864774700667502616) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472877) (lf 963853890657894424) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103053766869) (lf 16577495108) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719037) (lf 8781650074967428808752) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1122437) (lf 3162383) (lf 1122437) (lf 1122437)) (node (lf 3959808035) (lf 1135012668542779456) (lf 3959808035) (lf 3959808035)) (node (lf 98531217785703672605851654) (lf 963862686750916648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912811049) (lf 140746616209416) (lf 6912811049) (lf 6912811049))) (node (node (lf 10403111059) (lf 3293511) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961004) (lf 98966515908636) (lf 105564995961004) (lf 105564995961004)) (node (lf 5302181903) (lf 9298023803242437673012) (lf 5302181903) (lf 5302181903)) (node (lf 131407344877742) (lf 96767358402586) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12416393353) (lf 3539325) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 1144050653250650208) (lf 122609976533143) (lf 122609976533143)) (node (lf 991351) (lf 8117414147233648443406) (lf 991351) (lf 991351))) (node (node (lf 12953313433) (lf 107212853608476) (lf 12953313433) (lf 12953313433)) (node (lf 8523341883) (lf 7822194192156302082076) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701855) (lf 16577708126) (lf 69825498701855) (lf 69825498701855)) (node (lf 69826438225983) (lf 8707800059272789360708) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11208302727) (lf 3244315) (lf 11208302727) (lf 11208302727)) (node (lf 15906349229) (lf 116557561593940) (lf 15906349229) (lf 15906349229)) (node (lf 5436416071) (lf 9372080988917983051816) (lf 5436416071) (lf 5436416071)) (node (lf 7449976939) (lf 8781343808202534502408) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622741) (lf 117658348077086) (lf 12416622741) (lf 12416622741)) (node (lf 1712328) (lf 9150539925943575281722) (lf 1712328) (lf 1712328)) (node (lf 7584194609) (lf 129754184122416) (lf 7584194609) (lf 7584194609))) (node (node (lf 6862900449933387776138) (lf 11543863340) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026797) (lf 139651399532616) (lf 35738222026797) (lf 35738222026797)) (node (lf 136353804779672) (lf 806222407751811080) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615675) (lf 8707854076080038838292) (lf 8389615675) (lf 8389615675))) (node (node (lf 12148121769) (lf 1026927928699289640) (lf 12148121769) (lf 12148121769)) (node (lf 70922862567473) (lf 864776897878818844) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332690051153) (lf 936847138716516372) (lf 53332690051153) (lf 53332690051153)) (node (lf 9408965512754617893054) (lf 8707863110767084290118) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155655) (lf 70926620958785) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 107214464221236) (lf 11342766243) (lf 11342766243)) (node (lf 17248559281) (lf 9372080982320913285148) (lf 17248559281) (lf 17248559281)) (node (lf 15906676963) (lf 1062958375723958342) (lf 15906676963) (lf 15906676963))) (node (node (lf 900803497552822404) (lf 3506485) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731410598) (lf 1035953271707844708) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 876623) (lf 900814490990870572) (lf 876623) (lf 876623)) (node (lf 13429734148749317144620) (lf 9445723832432693313544) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671562903) (lf 3244397) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 98967589650476) (lf 1564823) (lf 1564823)) (node (lf 14295916693) (lf 1144019866925006912) (lf 14295916693) (lf 14295916693)) (node (lf 2056419) (lf 122059079008326) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730837) (lf 15301640259) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714830349899919622172) (lf 136354877866086) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1810525) (lf 16577151002) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8781532981377116962864) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1204363) (lf 3227907) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 900825487919087680) (lf 11879653543) (lf 11879653543)) (node (lf 125907840344261) (lf 7822257249148155150376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108012517094375590) (lf 78074452492296) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95667109314694) (lf 3440961) (lf 95667109314694) (lf 95667109314694)) (node (lf 11215908654132681343016) (lf 139646433361987) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832771277) (lf 864786793483468846) (lf 14832771277) (lf 14832771277)) (node (lf 1957999) (lf 140747018862606) (lf 1957999) (lf 1957999))) (node (node (lf 1261038683667202056) (lf 3375481) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639513) (lf 102266661453876) (lf 8120639513) (lf 8120639513)) (node (lf 52232641470535) (lf 9150620998433449492552) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852433461) (lf 130857722298476) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966579343) (lf 1134990678310223896) (lf 14966579343) (lf 14966579343)) (node (lf 139100905906333) (lf 7895918118056491204636) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135028616763703500) (lf 16577511494) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 139104664527069) (lf 9445615774628938547260) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 1342130966160048162) (lf 109960491696200) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 118210990497927) (lf 1134999473396383784) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121000009) (lf 8707502788712033533960) (lf 8121000009) (lf 8121000009))) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (node (lf 434227) (lf 116558702215196) (lf 434227) (lf 434227)) (node (lf 1712209) (lf 900818889037381684) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 114359544709146) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 126456722931776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430150809) (lf 1117018059967430756) (lf 14430150809) (lf 14430150809)) (node (lf 2040055) (lf 8191246159524894654478) (lf 2040055) (lf 2040055))) (node (node (lf 105563720745112) (lf 1144000076588236828) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575583) (lf 783712104586002460) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418591) (lf 16577822828) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985951) (lf 8707854102468317904964) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 13355835527) (lf 13355835527)) (node (lf 4228259887) (lf 117657073090646) (lf 4228259887) (lf 4228259887)) (node (lf 44535120437257) (lf 7379508371979579588652) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255299691) (lf 7231970428395444469768) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516071190661) (lf 3539287) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 138549069316126) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 1135009369001164858) (lf 14430150867) (lf 14430150867)) (node (lf 8657969233) (lf 108864268189756) (lf 8657969233) (lf 8657969233))) (node (node (lf 8043618172539877081226) (lf 13087653934) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 14362083414) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869907) (lf 846775145363636232) (lf 6241869907) (lf 6241869907)) (node (lf 16980599003) (lf 8117360110635189665818) (lf 16980599003) (lf 16980599003))) (node (node (lf 15369412777) (lf 94567329038380) (lf 15369412777) (lf 15369412777)) (node (lf 11806492703664705601584) (lf 954848890426392604) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1585337444088922204) (lf 882803945067020336) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023841377) (lf 8191345275000580702288) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548883) (lf 141304359002361) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 864793392365174842) (lf 11745419427) (lf 11745419427)) (node (lf 680003) (lf 774706004842872862) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 990906279244038224) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652502148) (lf 3424567) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176664227982) (lf 1135032463510175844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1486246157188972610) (lf 963864884700430380) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127639781) (lf 9445804897225986129928) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429642899) (lf 3162479) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 116559775957036) (lf 2023575) (lf 2023575)) (node (lf 14832804037) (lf 954873078608461896) (lf 14832804037) (lf 14832804037)) (node (lf 1859763) (lf 120960238452816) (lf 1859763) (lf 1859763))) (node (node (lf 34636696870927) (lf 1138800) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557187741) (lf 138555109113976) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057749) (lf 16577331248) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 8191246178216592326704) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 11879653513) (lf 105562445185088) (lf 11879653513) (lf 11879653513)) (node (lf 7822338331541218279556) (lf 7822320299542938452008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121016421) (lf 103363220307976) (lf 8121016421) (lf 8121016421))) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333661736) (lf 1144050657881211000) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15906611405) (lf 1144009971320225838) (lf 15906611405) (lf 15906611405)) (node (lf 110621361578709332567834702) (lf 107762072190996) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893321) (lf 3506553) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 12080513076) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856248573974) (lf 1144024264971518024) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114357) (lf 6936768483318561112078) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014032031887) (lf 837755301926486044) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 7379454319987958022172) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298154428528259072156) (lf 16577593424) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345131228) (lf 8781541995173441486908) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 109958679560259) (lf 1417261) (lf 1417261)) (node (lf 963880284776317062) (lf 9150611973642008690728) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8121098281) (lf 7674512142180183867400) (lf 8121098281) (lf 8121098281))) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 10469900316) (lf 1466531) (lf 1466531)) (node (lf 1513262256791076936) (lf 1135006070466281524) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8657969263) (lf 130852219371546) (lf 8657969263) (lf 8657969263))) (node (node (lf 10404368998033204142098) (lf 10470121500) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 138001528610971) (lf 139650862661696) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711852233) (lf 1135043453861691504) (lf 16711852233) (lf 16711852233)) (node (lf 2039929) (lf 8781650056275731136526) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 954849991749959710) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 810733702350274588) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424395685918) (lf 16577839214) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358756543) (lf 9445732872617296904260) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1122313) (lf 3506473) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 1144031962425442390) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512069) (lf 9297969755648862617644) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 8191237149027105013768) (lf 16040960235) (lf 16040960235))) (node (node (lf 6641530511650192507012) (lf 3293533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 466967) (lf 102265856147496) (lf 466967) (lf 466967)) (node (lf 14430134419) (lf 900825485033406528) (lf 14430134419) (lf 14430134419)) (node (lf 1007733) (lf 129754989428796) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569883) (lf 12482797626) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 139652339056726) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087579) (lf 1112503466297262088) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 8707755000186771390490) (lf 17114816699) (lf 17114816699))) (node (node (lf 15369347205) (lf 1135001672419401772) (lf 15369347205) (lf 15369347205)) (node (lf 12953575601) (lf 85769423945756) (lf 12953575601) (lf 12953575601)) (node (lf 15504023779) (lf 882808893070671932) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 8707863116264642429008) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1138821) (lf 141304291885304) (lf 1138821) (lf 1138821)) (node (lf 15503515783) (lf 963872584167505978) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 86868935573534) (lf 1728707) (lf 1728707)) (node (lf 6913024071) (lf 1112518864292118608) (lf 6913024071) (lf 6913024071))) (node (node (lf 1215997190170861574) (lf 3440955) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62125695688749) (lf 1135033559263707238) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679499) (lf 1144008871808598060) (lf 1679499) (lf 1679499)) (node (lf 130307497500845) (lf 103363622961166) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 136350985551916) (lf 3825639465) (lf 3825639465)) (node (lf 14295802005) (lf 9371900862525073948744) (lf 14295802005) (lf 14295802005)) (node (lf 8389599349) (lf 140751448047696) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551960982613777399830) (lf 16912572540) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557138605) (lf 702645112269930520) (lf 106115557138605) (lf 106115557138605)) (node (lf 12839492374438441861204) (lf 16577429564) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 8781587024572645507120) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 1409359877) (lf 1409359877)) (node (lf 3154485283) (lf 105560633008192) (lf 3154485283) (lf 3154485283)) (node (lf 1630279) (lf 900812291967615016) (lf 1630279) (lf 1630279)) (node (lf 7584145481) (lf 120955406614536) (lf 7584145481) (lf 7584145481))) (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766697) (lf 10201464856) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449747535) (lf 837768494254080052) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 122055723565076) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1253525) (lf 3375485) (lf 1253525) (lf 1253525)) (node (lf 12416524441) (lf 117660227125306) (lf 12416524441) (lf 12416524441)) (node (lf 14967038103) (lf 126451354222688) (lf 14967038103) (lf 14967038103)) (node (lf 16443547861) (lf 8117360104038119899150) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592719) (lf 954848892238331932) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 9150341751067296202780) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701915) (lf 16577691740) (lf 69825498701915) (lf 69825498701915)) (node (lf 9335178535360133824700) (lf 8707755023276515573828) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764917767) (lf 3490073) (lf 4764917767) (lf 4764917767)) (node (lf 59927477755949) (lf 116557561462868) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646665) (lf 1134999473396514856) (lf 1646665) (lf 1646665)) (node (lf 13282160192310947151912) (lf 8781316786604770230280) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 83418980732527781374738436) (lf 3260753) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 92369580261406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027423944) (lf 9298023806540972556346) (lf 14027423944) (lf 14027423944)) (node (lf 70926084202545) (lf 108863462883376) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 102815008792731) (lf 13087522846) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 126457259802696) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136353804878024) (lf 9127223304) (lf 136353804878024) (lf 136353804878024)) (node (lf 17249018041) (lf 7674728321559367811092) (lf 17249018041) (lf 17249018041))) (node (node (lf 15369314467) (lf 1134993976845107230) (lf 15369314467) (lf 15369314467)) (node (lf 9371810785588751483038) (lf 7822257242551085383708) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610177982622) (lf 882803942785318926) (lf 122610177982622) (lf 122610177982622)) (node (lf 9445881521099734106334) (lf 8707800060372300988486) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205152083657170950) (lf 3326251) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524477583) (lf 7516979267) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490512009) (lf 9297996777246626889772) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 8191246156226359771144) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 11275075624) (lf 1564857) (lf 1564857)) (node (lf 51132995625029) (lf 105560633245760) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 114362363281476) (lf 2056437) (lf 2056437))) (node (node (lf 12684861595) (lf 13422911560) (lf 12684861595) (lf 12684861595)) (node (lf 35738221912093) (lf 16643981408) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846135515) (lf 12013649934) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 9445723842328297963546) (lf 2072701) (lf 2072701))) (node (node (lf 1026915284316078212) (lf 95665028358190) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 12953559225) (lf 1026906484464451612) (lf 12953559225) (lf 12953559225)) (node (lf 8634112179769926238370) (lf 990899682174271556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590897) (lf 9445804936808404729936) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 155653) (lf 70926889394241) (lf 9445795937305731367006) (lf 155653)) (node (lf 3154452519) (lf 107214464090164) (lf 3154452519) (lf 3154452519)) (node (lf 12953526449) (lf 1134992876326748188) (lf 12953526449) (lf 12953526449)) (node (lf 7315693637) (lf 1153057307447263300) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325701) (lf 3326257) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384938639) (lf 138551552344160) (lf 131403384938639) (lf 131403384938639)) (node (lf 936859236700815496) (lf 9298023798844391161900) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930661) (lf 9445669789237164769288) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5838659603) (lf 3309929) (lf 5838659603) (lf 5838659603)) (node (lf 1466535) (lf 138549740404776) (lf 1466535) (lf 1466535)) (node (lf 12544308438262509879316) (lf 9150611986836148224064) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023651) (lf 140750642741316) (lf 2023651) (lf 2023651))) (node (node (lf 12684861589) (lf 1138784) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810909) (lf 136354743648356) (lf 68723570810909) (lf 68723570810909)) (node (lf 14698569883) (lf 9933086740) (lf 14698569883) (lf 14698569883)) (node (lf 68727329366109) (lf 8117450194722365145136) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1204359) (lf 141304157634752) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 1135009370007896122) (lf 3288670217) (lf 3288670217)) (node (lf 11953868501719538221060) (lf 783718700582027304) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143297191) (lf 1153057309057876060) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 96217938911367) (lf 3350935) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695672361) (lf 138546787516483) (lf 62125695672361) (lf 62125695672361)) (node (lf 1925259) (lf 9372062976718496792620) (lf 1925259) (lf 1925259)) (node (lf 1135037413930401964) (lf 122055320911886) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1261038683667218452) (lf 3506547) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120705081) (lf 11677859886) (lf 8120705081) (lf 8120705081)) (node (lf 134704470204565) (lf 1026930673720262728) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 129757271130206) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546511) (lf 83572212629528) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472861) (lf 83570400690200) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053766813) (lf 13288128563) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 8781713125362212110384) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (node (lf 7181131823) (lf 1135014321366990912) (lf 7181131823) (lf 7181131823)) (node (lf 98531217821732469624815622) (lf 1035920280117837864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121098341) (lf 5460875831733246869512) (lf 8121098341) (lf 8121098341))) (node (node (lf 14161207443) (lf 3342663) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961000) (lf 102265050841116) (lf 105564995961000) (lf 105564995961000)) (node (lf 7449862223) (lf 7822320306140008218676) (lf 7449862223) (lf 7449862223)) (node (lf 139654017663150) (lf 103364428267546) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1253513) (lf 3359103) (lf 1253513) (lf 1253513)) (node (lf 4094124059) (lf 109964048269376) (lf 4094124059) (lf 4094124059)) (node (lf 9076798001593970114710) (lf 1144052852273938528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 8781532962685419290638) (lf 1040503) (lf 1040503))) (node (node (lf 12953297049) (lf 1116978478823964700) (lf 12953297049) (lf 12953297049)) (node (lf 4228243487) (lf 774704904257503260) (lf 4228243487) (lf 4228243487)) (node (lf 69825364451415) (lf 15838576691) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634747966) (lf 8781587035567761784900) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355786375) (lf 3277083) (lf 13355786375) (lf 13355786375)) (node (lf 129754989985965) (lf 116561319690324) (lf 129754989985965) (lf 129754989985965)) (node (lf 44535120453641) (lf 783720900679024684) (lf 44535120453641) (lf 44535120453641)) (node (lf 8255283307) (lf 7231916385199915925512) (lf 8255283307) (lf 8255283307))) (node (node (lf 117110136283283) (lf 3359063) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443187381) (lf 10603986974) (lf 16443187381) (lf 16443187381)) (node (lf 5839167571) (lf 102262098362426) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186193) (lf 130853695766576) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8043492070650799079562) (lf 11543273516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 14227865684) (lf 35738222026781) (lf 35738222026781)) (node (lf 136353670561944) (lf 806225706286743560) (lf 136353670561944) (lf 136353670561944)) (node (lf 8523833435) (lf 9445732846229017837588) (lf 8523833435) (lf 8523833435))) (node (node (lf 11611218053) (lf 1035935127954047016) (lf 11611218053) (lf 11611218053)) (node (lf 11806208975238779568176) (lf 9298023790048298139676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 70925010329693) (lf 806241100657721370) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 8781650087062056714310) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 286727) (lf 70926084087873) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 1135006071473012788) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 7822176178857304195102) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789637) (lf 1112518863621029958) (lf 15369789637) (lf 15369789637))) (node (node (lf 900812293645844612) (lf 3522869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071953480082833550) (lf 125353654616164) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 745539) (lf 9150485875051465343020) (lf 745539) (lf 745539)) (node (lf 13429788193594314407980) (lf 8707863076682223829000) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10268893319) (lf 3260781) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 102266124582956) (lf 2023615) (lf 2023615)) (node (lf 121510330785989) (lf 9298276011418640646208) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056403) (lf 129755660517446) (lf 2056403) (lf 2056403))) (node (node (lf 990895282651873428) (lf 15302418532) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 95509714830349899516968988) (lf 16643981424) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725987057755) (lf 11811577904) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 9445615768031868780592) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 11342766217) (lf 900825483422752832) (lf 11342766217) (lf 11342766217)) (node (lf 112713432342661) (lf 7379562412976084877352) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720617126) (lf 81372987424776) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95668115988618) (lf 3522881) (lf 95668115988618) (lf 95668115988618)) (node (lf 11216124826914795126824) (lf 139651063988336) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15906513101) (lf 900815590502498350) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574823) (lf 84672327663636) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268893333) (lf 3408249) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 105565196386356) (lf 12953526453) (lf 12953526453)) (node (lf 52232641372183) (lf 9371981927318366765128) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 140753327095916) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966841503) (lf 756690508633669660) (lf 14966841503) (lf 14966841503)) (node (lf 7084401006900703232156) (lf 711654509474201628) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 995415378645057692) (lf 13959299123) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 139104664527037) (lf 8117459208518689669180) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370924) (lf 109957605818435) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127007083520135) (lf 1144006672785342504) (lf 127007083520135) (lf 127007083520135)) (node (lf 8120999977) (lf 5682263782215928414216) (lf 8120999977) (lf 8120999977))) (node (node (lf 46730922074131) (lf 3244363) (lf 46730922074131) (lf 46730922074131)) (node (lf 483379) (lf 10469769244) (lf 483379) (lf 483379)) (node (lf 53331750412361) (lf 98963563479092) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084202605) (lf 120956614574106) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673631771) (lf 3309953) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 12885819456) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711868617) (lf 9298276031209849946212) (lf 16711868617) (lf 16711868617)) (node (lf 2089207) (lf 8781541969884674048014) (lf 2089207) (lf 2089207))) (node (node (lf 12886196380) (lf 810734803673841694) (lf 12886196380) (lf 12886196380)) (node (lf 17114341567) (lf 6862999529118679597084) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424664186958) (lf 15972810803) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985919) (lf 8781641078763290329156) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13355901063) (lf 3408159) (lf 13355901063) (lf 13355901063)) (node (lf 3288719375) (lf 1035945571368353878) (lf 3288719375) (lf 3288719375)) (node (lf 4899512329) (lf 810742497369554988) (lf 4899512329) (lf 4899512329)) (node (lf 909419) (lf 7305793433487435923464) (lf 909419) (lf 909419))) (node (node (lf 117110136316053) (lf 3178845) (lf 117110136316053) (lf 117110136316053)) (node (lf 16443154581) (lf 139648580960286) (lf 16443154581) (lf 16443154581)) (node (lf 14698586323) (lf 1144016568390123578) (lf 14698586323) (lf 14698586323)) (node (lf 8657969201) (lf 114361826410556) (lf 8657969201) (lf 8657969201))) (node (node (lf 1286173) (lf 12080734260) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 14362214486) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255152219) (lf 882803942382665736) (lf 8255152219) (lf 8255152219)) (node (lf 16980598971) (lf 7231970438291049119770) (lf 16980598971) (lf 16980598971))) (node (node (lf 15369314437) (lf 94565516730412) (lf 15369314437) (lf 15369314437)) (node (lf 11806492703664705568816) (lf 9298113862040845713436) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1585337444088922192) (lf 891811144321777712) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70927023841345) (lf 8707854109065387671632) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 548899) (lf 141304359002305) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 900822189384204346) (lf 15503515811) (lf 15503515811)) (node (lf 811075) (lf 9371720695450234617886) (lf 811075) (lf 811075)) (node (lf 16443547845) (lf 1112510068198965328) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171595) (lf 3522871) (lf 1171595) (lf 1171595)) (node (lf 1450033) (lf 126453166243942) (lf 1450033) (lf 1450033)) (node (lf 1679555) (lf 9371909854331165917228) (lf 1679555) (lf 1679555)) (node (lf 130307900350637) (lf 81373390077966) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10671546503) (lf 3211631) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 11543511084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443482325) (lf 8486457146985404858440) (lf 16443482325) (lf 16443482325)) (node (lf 1728691) (lf 122059750096976) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915343) (lf 1597552) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472891) (lf 139654620758136) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555767837) (lf 12616958003) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 8707755012281399296048) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 12416524425) (lf 105559559266368) (lf 12416524425) (lf 12416524425)) (node (lf 8412634141899923931268) (lf 900812290893873192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040457) (lf 107761266884616) (lf 6913040457) (lf 6913040457))) (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526761) (lf 1144052853146370172) (lf 97318524526761) (lf 97318524526761)) (node (lf 1062970472298815684) (lf 1116988373153480750) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 110620845065368920025317422) (lf 108861583835156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1253527) (lf 3539321) (lf 1253527) (lf 1253527)) (node (lf 12953526441) (lf 138550545711156) (lf 12953526441) (lf 12953526441)) (node (lf 14967038163) (lf 116555749523540) (lf 14967038163) (lf 14967038163)) (node (lf 16980549861) (lf 7231916388498450808846) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076303) (lf 864776899690758172) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 8412471988117571960860) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1135028616360984732) (lf 14764703795) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 9445872513900345131196) (lf 8707800054874742849596) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 1543626759) (lf 1543626759)) (node (lf 4094042157) (lf 1117002668079775816) (lf 4094042157) (lf 4094042157)) (node (lf 1035937878814244998) (lf 1035920280788975656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7583899689) (lf 8117233999950018412552) (lf 7583899689) (lf 7583899689))) (node (node (lf 46732801155093) (lf 3178833) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 136349911810076) (lf 1466515) (lf 1466515)) (node (lf 1513271052884099144) (lf 1144013269855240244) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7584211025) (lf 140747824168986) (lf 7584211025) (lf 7584211025))) (node (node (lf 10404369013426501156891) (lf 10469531676) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 855787295844221082) (lf 117661166649416) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14295834777) (lf 1144050653250650224) (lf 14295834777) (lf 14295834777)) (node (lf 13872528070710259515448) (lf 6936669407425293664276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1859747) (lf 86870747512862) (lf 1859747) (lf 1859747)) (node (lf 12819226783) (lf 9150395794262824747036) (lf 12819226783) (lf 12819226783)) (node (lf 140202699612319) (lf 17181335680) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824415) (lf 9445795923012080205892) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154436111) (lf 1144031966183538774) (lf 3154436111) (lf 3154436111)) (node (lf 110514274869385) (lf 7084387488397454164012) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726115) (lf 9445615746041636225032) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822122132367603810436) (lf 3162463) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516119) (lf 105564391079976) (lf 516119) (lf 516119)) (node (lf 14698569875) (lf 8486403099391829803072) (lf 14698569875) (lf 14698569875)) (node (lf 1007699) (lf 130854501072956) (lf 1007699) (lf 1007699))) (node (node (lf 51131384569877) (lf 13087752250) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977645) (lf 15301640288) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255135771) (lf 1153019920025387016) (lf 8255135771) (lf 8255135771)) (node (lf 16846250171) (lf 8117504225823265783834) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369412741) (lf 1144021519279570988) (lf 15369412741) (lf 15369412741)) (node (lf 141300197744817) (lf 1134992876326617116) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772459235) (lf 891820490371940420) (lf 15772459235) (lf 15772459235)) (node (lf 70927023743073) (lf 8781650092559614853200) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204357) (lf 1157564759124410560) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 102263910301754) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 1144001175227334686) (lf 1859779) (lf 1859779)) (node (lf 7449927751) (lf 1071971072536854608) (lf 7449927751) (lf 7449927751))) (node (node (lf 1216014782356905990) (lf 3522875) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 35737416622121) (lf 1144040762276560998) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794243) (lf 1026915280557473836) (lf 1794243) (lf 1794243)) (node (lf 139104127393965) (lf 107761669537806) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 138550008840236) (lf 3825639449) (lf 3825639449)) (node (lf 16443416725) (lf 1035937872303882312) (lf 16443416725) (lf 16443416725)) (node (lf 8121131109) (lf 122060555403356) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579287) (lf 16913031292) (lf 10671579287) (lf 10671579287)) (node (lf 106115557138589) (lf 774702706307989528) (lf 106115557138589) (lf 106115557138589)) (node (lf 12839366271999406669852) (lf 13153894451) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 8191345257408394657840) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 4630585349) (lf 4630585349)) (node (lf 3959808045) (lf 107215269527616) (lf 3959808045) (lf 3959808045)) (node (lf 56630687883271) (lf 9150485872852442087464) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584145449) (lf 122054918258696) (lf 7584145449) (lf 7584145449))) (node (node (lf 10134659219) (lf 3162439) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544936) (lf 86871887822876) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436465167) (lf 9297996781644673400884) (lf 5436465167) (lf 5436465167)) (node (lf 140203773485231) (lf 129752305074196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715094446217) (lf 3391869) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622825) (lf 12483035194) (lf 16711622825) (lf 16711622825)) (node (lf 14430036119) (lf 136347495825504) (lf 14430036119) (lf 14430036119)) (node (lf 16443547829) (lf 8191147080333092323342) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 107212853477404) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 6641602571436743295004) (lf 4362592287) (lf 4362592287)) (node (lf 53332690034719) (lf 14898937907) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445872510601273245884) (lf 9445624786226239815748) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4765048839) (lf 3522841) (lf 4765048839) (lf 4765048839)) (node (lf 12685025453) (lf 116561319559252) (lf 12685025453) (lf 12685025453)) (node (lf 44535120453701) (lf 1144006672785473576) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196226605658472488) (lf 7674539163777948139528) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 83418980840616371454885892) (lf 3293521) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716797751741530132) (lf 94568603549726) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14027423944) (lf 900822187572265018) (lf 14027423944) (lf 14027423944)) (node (lf 62129856716849) (lf 114361021104176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120407194837147) (lf 11275427880) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998078618) (lf 13422690376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 117661972889752) (lf 12013600776) (lf 117661972889752) (lf 117661972889752)) (node (lf 1153058410315284664) (lf 7674737328758622568468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12148121763) (lf 1144001176099864606) (lf 12148121763) (lf 12148121763)) (node (lf 1581121) (lf 837755299040804892) (lf 1581121) (lf 1581121)) (node (lf 139652943790238) (lf 936847138313863182) (lf 139652943790238) (lf 139652943790238)) (node (lf 9445881521099734106302) (lf 8781587036667273412678) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740205152083657170948) (lf 3178801) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221927) (lf 13087146080) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399365) (lf 7379562415175108132908) (lf 14027399365) (lf 14027399365)) (node (lf 1126030764565946594) (lf 9445624753240890982408) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7822230220957885309060) (lf 3440993) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515687) (lf 125355600674856) (lf 1515687) (lf 1515687)) (node (lf 46734814781461) (lf 1116998268757999680) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 120959433146436) (lf 2007267) (lf 2007267))) (node (node (lf 14832345243) (lf 13422362691) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311917) (lf 16912449632) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832853147) (lf 9530433550) (lf 14832853147) (lf 14832853147)) (node (lf 68727732019293) (lf 7305757426680649449520) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1026919682362589316) (lf 107214061568046) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 141300197728441) (lf 9150611967044938924060) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 999906881429028932) (lf 1876069) (lf 1876069)) (node (lf 70926889590881) (lf 8707863122861712195676) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 286725) (lf 70926621089889) (lf 286725) (lf 286725)) (node (lf 6912548903) (lf 98965375549492) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695665) (lf 1144000075715706908) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 936857586157355078) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261243017) (lf 3375413) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458745999) (lf 139647305891936) (lf 131404458745999) (lf 131404458745999)) (node (lf 647235) (lf 7822320301741961707564) (lf 647235) (lf 647235)) (node (lf 68726792429613) (lf 8191345235418162102280) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838725143) (lf 3178861) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 139649252048936) (lf 1466519) (lf 1466519)) (node (lf 14832804051) (lf 1116998268758130752) (lf 14832804051) (lf 14832804051)) (node (lf 2023635) (lf 114362497499206) (lf 2023635) (lf 2023635))) (node (node (lf 14832345237) (lf 1597536) (lf 14832345237) (lf 14832345237)) (node (lf 68723570745373) (lf 138553766936676) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846119067) (lf 16577101844) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 8191237171017337569328) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 3825541129) (lf 1144016569262653498) (lf 3825541129) (lf 3825541129)) (node (lf 11953940559313576148996) (lf 783718701655769128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846534) (lf 1153057309192093790) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 783713206178758790) (lf 3375425) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446957) (lf 138551552344176) (lf 62126769446957) (lf 62126769446957)) (node (lf 1053962173263921290) (lf 837765195719196718) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 9298226494919463764140) (lf 129751902421006) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428896601853558792) (lf 3539315) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 136351119769646) (lf 3825541145) (lf 3825541145)) (node (lf 9003002017000365523092) (lf 9150611991234194735176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 130856782774366) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966579351) (lf 1035911486507892760) (lf 14966579351) (lf 14966579351)) (node (lf 103915996946589) (lf 1134990677303492632) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103053717661) (lf 13289021510) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653501) (lf 7305793462074738245692) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (node (lf 7181131811) (lf 1144019867797536832) (lf 7181131811) (lf 7181131811)) (node (lf 98531217821735768159698950) (lf 92366493712424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584129097) (lf 7674485120582419595272) (lf 7584129097) (lf 7584129097))) (node (node (lf 14161240211) (lf 3490121) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944616) (lf 105563585773596) (lf 105564995944616) (lf 105564995944616)) (node (lf 6375989263) (lf 900818887963639860) (lf 6375989263) (lf 6375989263)) (node (lf 139654017630382) (lf 107762474844186) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1515673) (lf 3383707) (lf 1515673) (lf 1515673)) (node (lf 4228341787) (lf 12885688384) (lf 4228341787) (lf 4228341787)) (node (lf 14430150857) (lf 1035953266137808996) (lf 14430150857) (lf 14430150857)) (node (lf 974951) (lf 7674737325460087685134) (lf 974951) (lf 974951))) (node (node (lf 105563720745112) (lf 1116999920441557020) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575611) (lf 774704905331245084) (lf 12953575611) (lf 12953575611)) (node (lf 52232909938719) (lf 15839158380) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634616894) (lf 9445669822222513602628) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134610055) (lf 3293467) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 1135023663659057236) (lf 1433647) (lf 1433647)) (node (lf 4899528713) (lf 6862999537914772619308) (lf 4899528713) (lf 4899528713)) (node (lf 893035) (lf 7674638242969750470664) (lf 893035) (lf 893035))) (node (node (lf 99516339658901) (lf 3408215) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058197) (lf 126454441230366) (lf 12685058197) (lf 12685058197)) (node (lf 6107603027) (lf 1135009369001033786) (lf 6107603027) (lf 6107603027)) (node (lf 70926084186161) (lf 140749300564016) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8043618172539944263818) (lf 13087637548) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 14227996756) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794139) (lf 666607519627640840) (lf 1794139) (lf 1794139)) (node (lf 17114833147) (lf 6936768489915630878746) (lf 17114833147) (lf 17114833147))) (node (node (lf 15369347241) (lf 107213658914856) (lf 15369347241) (lf 15369347241)) (node (lf 96718788228421268288241712) (lf 900805694897848348) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010329681) (lf 936847139119169562) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841401) (lf 8781713137456840015942) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 548871) (lf 116061638510497148659695712) (lf 548871) (lf 548871)) (node (lf 11342766215) (lf 1144013270727770164) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 7895981169550786134046) (lf 565315) (lf 565315)) (node (lf 134706081079493) (lf 1112519963132674118) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7379454317793297612932) (lf 3359031) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410574) (lf 125357412712548) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 876611) (lf 9371846803936382615596) (lf 876611) (lf 876611)) (node (lf 13429788191944845590572) (lf 8781650052977196253192) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429659287) (lf 3309933) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 105564659515436) (lf 1368215) (lf 1368215)) (node (lf 121510330785941) (lf 9372062987713613070400) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056371) (lf 130855172161606) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 15436177510) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 16912449648) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718605909) (lf 12013928496) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 7674737344151785357360) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597579) (lf 3326211) (lf 1597579) (lf 1597579)) (node (lf 97318121824393) (lf 954868683447631936) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 864783493874843688) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 84671522357256) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 783713206178758790) (lf 3547567) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11216124835161333678124) (lf 1135043458626453624) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832738501) (lf 1035923578652721198) (lf 14832738501) (lf 14832738501)) (node (lf 62129856897071) (lf 96766955749396) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84122774184073) (lf 3424633) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 109963242962996) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856248672278) (lf 1117002666804641864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 140753461313646) (lf 16712114405) (lf 16712114405))) (node (node (lf 87421577519247) (lf 774704907143184412) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 9371657643955939688476) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1135028616763703452) (lf 13960110160) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 8191246184813662093372) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965354530) (lf 1035937874786959432) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127008023044231) (lf 8486529186987256873000) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778593321) (lf 7231790284410349322248) (lf 6778593321) (lf 6778593321))) (node (node (lf 46731190509587) (lf 3260747) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482931) (lf 125354795368476) (lf 1482931) (lf 1482931)) (node (lf 62128917192783) (lf 1135006070466150452) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 122056126218266) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738740763) (lf 10201686040) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528627387) (lf 136352327729216) (lf 138001528627387) (lf 138001528627387)) (node (lf 14430052505) (lf 1117019159479058534) (lf 14430052505) (lf 14430052505)) (node (lf 2023655) (lf 8117504219226196017166) (lf 2023655) (lf 2023655))) (node (node (lf 12886196376) (lf 864777999202385950) (lf 12886196376) (lf 12886196376)) (node (lf 12819325103) (lf 7084360458003596869660) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 15973376110) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887647) (lf 9445723865418042146884) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13356032135) (lf 3440927) (lf 13356032135) (lf 13356032135)) (node (lf 7449485359) (lf 117657073221718) (lf 7449485359) (lf 7449485359)) (node (lf 5436416009) (lf 8412526040109193527340) (lf 5436416009) (lf 5436416009)) (node (lf 876643) (lf 7674728314962298044424) (lf 876643) (lf 876643))) (node (node (lf 117108525670533) (lf 3195229) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 94569274638376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 9298276008120105762874) (lf 14295916691) (lf 14295916691)) (node (lf 7583965233) (lf 120958896275516) (lf 7583965233) (lf 7583965233))) (node (node (lf 33537051025429) (lf 13087703092) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 136353804124246) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241869851) (lf 1112497968739041288) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 8117414153830718210074) (lf 17114816747) (lf 17114816747))) (node (node (lf 12148121733) (lf 107213927350316) (lf 12148121733) (lf 12148121733)) (node (lf 11806492703664571351088) (lf 963856088607408156) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1585337444088905808) (lf 999897535378866224) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 70927023808625) (lf 8781641085360360095824) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358969537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745419399) (lf 954865384912748602) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 783713204097630238) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260036) (lf 1112511167710609488) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1269899) (lf 3359035) (lf 1269899) (lf 1269899)) (node (lf 26941189365801) (lf 126456924340326) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794253) (lf 94565516967980) (lf 1794253) (lf 1794253)) (node (lf 139104127590605) (lf 84671925010446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429708439) (lf 3244399) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 125355869110316) (lf 1515577) (lf 1515577)) (node (lf 14832803989) (lf 954873079682203720) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056518695862450) (lf 129756331606096) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882882575) (lf 16644137080) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 139654889193596) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 12617932860) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768189) (lf 8117504237917893689392) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222793) (lf 1035935129564659776) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 8412616109902717845544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040425) (lf 108860778528776) (lf 6913040425) (lf 6913040425))) (node (node (lf 5570207763) (lf 3260741) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783085) (lf 85772107743256) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 1144009971320356910) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 114359142055956) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268876937) (lf 3187075) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 105565599039546) (lf 12953526425) (lf 12953526425)) (node (lf 14430134471) (lf 117655261151318) (lf 14430134471) (lf 14430134471)) (node (lf 16980549845) (lf 7305703364793423233038) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592731) (lf 900805696709787676) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 8486258964412544385052) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 14765416540) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 7674737355146901635140) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 2617368583) (lf 2617368583)) (node (lf 7315267629) (lf 1135017065582231619) (lf 7315267629) (lf 7315267629)) (node (lf 8486466154191170060422) (lf 9150620980841263448104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8120770601) (lf 8191020976244990836744) (lf 8120770601) (lf 8120770601))) (node (node (lf 46732801187861) (lf 3211601) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 138548935098396) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756686) (lf 864793389479493690) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584210993) (lf 103365904662576) (lf 7584210993) (lf 7584210993))) (node (node (lf 10404369013426366930962) (lf 13087506460) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004373065261234) (lf 13422559304) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711852185) (lf 1144052852273938544) (lf 16711852185) (lf 16711852185)) (node (lf 17249018101) (lf 8117261028144852451348) (lf 17249018101) (lf 17249018101))) (node (node (lf 11611218083) (lf 1035914785042776094) (lf 11611218083) (lf 11611218083)) (node (lf 17114325167) (lf 9297969746852769595420) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579551) (lf 17181892736) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824383) (lf 8117504250012521594950) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205143286557491204) (lf 3195179) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243471) (lf 125357412614240) (lf 4228243471) (lf 4228243471)) (node (lf 14027399367) (lf 7379535393577343860780) (lf 14027399367) (lf 14027399367)) (node (lf 16846266603) (lf 7674737322161552801800) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957885309074) (lf 3277151) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 109962437656616) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8043744303020015894674) (lf 900825486107148352) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 140750105870396) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164998020038606868) (lf 12886040640) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738221977629) (lf 15435874400) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967087323) (lf 1153057303420731400) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 8191291202118238208026) (lf 16846119099) (lf 16846119099))) (node (node (lf 810742502202294404) (lf 954858787842981934) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 17248559295) (lf 1144000075715575836) (lf 17248559295) (lf 17248559295)) (node (lf 15772475619) (lf 1112497972765573188) (lf 15772475619) (lf 15772475619)) (node (lf 70927023743041) (lf 8781713142954398154832) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1335429) (lf 1157564759124410560) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 102263910432826) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 7379472340983537303592) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1153035865829670992) (lf 6912794663) (lf 6912794663))) (node (node (lf 1216014783430647814) (lf 3178813) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 62125695688745) (lf 136348770959472) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925315) (lf 1116987273641852972) (lf 1925315) (lf 1925315)) (node (lf 1135037413930598604) (lf 108861181181966) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13745439023113) (lf 3342703) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639541) (lf 139649520484396) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 109958679756872) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 129757136912476) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579279) (lf 17047249022) (lf 10671579279) (lf 10671579279)) (node (lf 139101174472885) (lf 783709905562746904) (lf 139101174472885) (lf 139101174472885)) (node (lf 12839492374438441861148) (lf 13154803780) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 8707854091473201627184) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 4630683653) (lf 4630683653)) (node (lf 7181033517) (lf 1116998270033264704) (lf 7181033517) (lf 7181033517)) (node (lf 98531217821735768226848834) (lf 9371846801737359360040) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016393) (lf 129751499767816) (lf 8121016393) (lf 8121016393))) (node (node (lf 10403094675) (lf 3211591) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544936) (lf 92369446043676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6375989319) (lf 864790090944610356) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 130851816718356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268876937) (lf 3416479) (lf 10268876937) (lf 10268876937)) (node (lf 16711622809) (lf 12483166266) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 138546787516512) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443416757) (lf 8707655914397899292686) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671595673) (lf 1026927927893983260) (lf 10671595673) (lf 10671595673)) (node (lf 8523358271) (lf 6862963500321660567580) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 14899634270) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 8117504248913009967172) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3162395) (lf 9597689991) (lf 9597689991)) (node (lf 15906250925) (lf 1026937276360065108) (lf 15906250925) (lf 15906250925)) (node (lf 4899528773) (lf 9298275998224501112872) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605524254760) (lf 8117261021547782684680) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 99516071190675) (lf 3342673) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685090997) (lf 102265185058846) (lf 12685090997) (lf 12685090997)) (node (lf 14027423944) (lf 8412670162993851039802) (lf 14027423944) (lf 14027423944)) (node (lf 8657969261) (lf 120958090969136) (lf 8657969261) (lf 8657969261))) (node (node (lf 102814874558611) (lf 11274838056) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548349) (lf 136352864600136) (lf 1548349) (lf 1548349)) (node (lf 136353804877976) (lf 9127780360) (lf 136353804877976) (lf 136353804877976)) (node (lf 2056315) (lf 8191291198819703324692) (lf 2056315) (lf 2056315))) (node (node (lf 15369347235) (lf 1144021518340046878) (lf 15369347235) (lf 15369347235)) (node (lf 35738356260913) (lf 9297996768450533867548) (lf 35738356260913) (lf 35738356260913)) (node (lf 139652943757470) (lf 1071955127135223822) (lf 139652943757470) (lf 139652943757470)) (node (lf 9445881521099733975230) (lf 9445669823322025230406) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92919001325703) (lf 3211569) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015240155279) (lf 136348770959456) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455598217) (lf 864785692898099244) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 8117504215927661133832) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 126455112319016) (lf 1515671) (lf 1515671)) (node (lf 64327672045637) (lf 1135012667535917120) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007251) (lf 122058944790596) (lf 2007251) (lf 2007251))) (node (node (lf 103914386186389) (lf 13423370312) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 17046683744) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967070931) (lf 16577052686) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492573) (lf 8117414165925346115632) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1026919682631024772) (lf 1116999921649516590) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 12953559217) (lf 1035913683719208988) (lf 12953559217) (lf 12953559217)) (node (lf 7315693667) (lf 1062957276212330564) (lf 7315693667) (lf 7315693667)) (node (lf 70926889590849) (lf 8781650099156684619868) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 548869) (lf 70926621089857) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 98963563241524) (lf 6912598055) (lf 6912598055)) (node (lf 17248559289) (lf 9298275991627431346204) (lf 17248559289) (lf 17248559289)) (node (lf 130307497681093) (lf 1112503470458011718) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 756688309476966532) (lf 3391797) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 139651063988320) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 745551) (lf 8486403088396713525292) (lf 745551) (lf 745551)) (node (lf 13429788193594314408036) (lf 8781641045777941495816) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268893331) (lf 3195245) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 95669054717996) (lf 1564839) (lf 1564839)) (node (lf 14295916741) (lf 1135012667536048192) (lf 14295916741) (lf 14295916741)) (node (lf 2023603) (lf 120959567364166) (lf 2023603) (lf 2023603))) (node (node (lf 14832607389) (lf 15301959780) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919687724) (lf 15435956326) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9224371956933029675162) (lf 12013748250) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 8707746005082144538672) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145800) (lf 1144021520219095098) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953940565910645915652) (lf 7379508369780556333096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846502) (lf 1153057310265835630) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 86871016292486) (lf 3408193) (lf 86871016292486) (lf 86871016292486)) (node (lf 62126769446953) (lf 139647305891952) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027432133) (lf 864786792409727022) (lf 14027432133) (lf 14027432133)) (node (lf 1135037413527748780) (lf 130851414065166) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1261038683667218440) (lf 3252619) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639529) (lf 138550143057966) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 1035937872975020104) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 140752387571806) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819095695) (lf 83572212760600) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971869) (lf 1143997876692451352) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053652125) (lf 13288529990) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224522429) (lf 8117450201319434911804) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221666949) (lf 3260687) (lf 13221666949) (lf 13221666949)) (node (lf 1342104577880981538) (lf 1144021520621748288) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 127008023060679) (lf 1116985074618466344) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584129065) (lf 8190993954647226564616) (lf 7584129065) (lf 7584129065))) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 7449731087) (lf 8486403092794760036404) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 108861986488346) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12416393353) (lf 3408255) (lf 12416393353) (lf 12416393353)) (node (lf 8254873627) (lf 125357211287616) (lf 8254873627) (lf 8254873627)) (node (lf 16711868629) (lf 9150621013826612281444) (lf 16711868629) (lf 16711868629)) (node (lf 974935) (lf 8117459183229922230286) (lf 974935) (lf 974935))) (node (node (lf 10604478616) (lf 1134992877333479452) (lf 10604478616) (lf 10604478616)) (node (lf 12953575599) (lf 9297933718055750565916) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451359) (lf 15838666860) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358985967) (lf 8191345268403510935620) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208351879) (lf 3326235) (lf 11208351879) (lf 11208351879)) (node (lf 3288719399) (lf 1144030862913814612) (lf 3288719399) (lf 3288719399)) (node (lf 5436416069) (lf 7084360466799689891884) (lf 5436416069) (lf 5436416069)) (node (lf 7449960547) (lf 8117360100739585015816) (lf 7449960547) (lf 7449960547))) (node (node (lf 117108525703317) (lf 3424599) (lf 117108525703317) (lf 117108525703317)) (node (lf 16443220149) (lf 136350046027806) (lf 16443220149) (lf 16443220149)) (node (lf 6107619411) (lf 9150611983537613340730) (lf 6107619411) (lf 6107619411)) (node (lf 62129722499121) (lf 107764756545596) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8043618171440365453450) (lf 11677491246) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 138552693194836) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376104027) (lf 806229004821676040) (lf 6376104027) (lf 6376104027)) (node (lf 16980599019) (lf 7674638252865355120666) (lf 16980599019) (lf 16980599019))) (node (node (lf 12148088965) (lf 1116999921246863400) (lf 12148088965) (lf 12148088965)) (node (lf 11806492703664705601592) (lf 9150485866255372320796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010313297) (lf 1112511164086730778) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841393) (lf 9445795924111591833670) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 286739) (lf 116061638501487749844697152) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 1144021519816441908) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 774706003769131038) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1153057307581481030) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294652502150) (lf 3408183) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8781505959783715618958) (lf 1117018065000661092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 876635) (lf 7896161321232462676012) (lf 876635) (lf 876635)) (node (lf 13429788193594314358828) (lf 9445732839631948070920) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671546515) (lf 3342701) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 109962706092076) (lf 2023591) (lf 2023591)) (node (lf 117112149942421) (lf 9372081002112122585152) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 140750776959046) (lf 1859795) (lf 1859795))) (node (node (lf 17044242358287) (lf 15436636262) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187757) (lf 17046683760) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718605853) (lf 11812134960) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 8117459201921619902512) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 963875882702389312) (lf 12416589993) (lf 12416589993)) (node (lf 8412670172896167502018) (lf 864783494948585512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7584145509) (lf 96766150443016) (lf 7584145509) (lf 7584145509))) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678120) (lf 1144050654123114616) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15906480325) (lf 95665028595758) (lf 15906480325) (lf 15906480325)) (node (lf 69826438291503) (lf 103364025614356) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893333) (lf 3449251) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 12080382004) (lf 12416622745) (lf 12416622745)) (node (lf 12618104419007622332438) (lf 1135017065582559304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114389) (lf 7305604285601620901902) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076311) (lf 878296495806578716) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401632412) (lf 6346436651858344083484) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1135028616763637916) (lf 13959618640) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139104127525053) (lf 8707755018878469062716) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965370914) (lf 109960491827272) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1035945575462789314) (lf 1026913081534218280) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121098313) (lf 7305577260705321746440) (lf 8121098313) (lf 8121098313))) (node (node (lf 29139004497941) (lf 3293515) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 126454307012636) (lf 1532083) (lf 1532083)) (node (lf 12396716473473078771784) (lf 1116991671688364084) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946225) (lf 129752707727386) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10404224882845128286226) (lf 13087473688) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001394393243) (lf 138551351017536) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711868569) (lf 1144040757645934694) (lf 16711868569) (lf 16711868569)) (node (lf 2023639) (lf 8707863079980758712334) (lf 2023639) (lf 2023639))) (node (node (lf 12886179992) (lf 900806796221415454) (lf 12886179992) (lf 12886179992)) (node (lf 12819325087) (lf 810733701276532764) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424664121374) (lf 15972884590) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887615) (lf 8707863109667572662340) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 1135024763170685014) (lf 26941189316623) (lf 26941189316623)) (node (lf 12101424440460528091144) (lf 810742498443296812) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1007723) (lf 8117450172732132589576) (lf 1007723) (lf 1007723))) (node (node (lf 117110136348821) (lf 3277149) (lf 117110136348821) (lf 117110136348821)) (node (lf 516153) (lf 95668786282536) (lf 516153) (lf 516153)) (node (lf 14698602707) (lf 7822320312737077985344) (lf 14698602707) (lf 14698602707)) (node (lf 70926083956785) (lf 122058407919676) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 51129237069845) (lf 12483387450) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860077) (lf 138552827412566) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255168603) (lf 936847137911209992) (lf 8255168603) (lf 8255168603)) (node (lf 17114816731) (lf 8191246166121964421146) (lf 17114816731) (lf 17114816731))) (node (node (lf 15369412781) (lf 1116999921515298860) (lf 15369412781) (lf 15369412781)) (node (lf 12953575613) (lf 9371909845535072895004) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 1112519961656279088) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808609) (lf 9445723872015111913552) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1106053) (lf 141304224751809) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 954870335869190202) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 9150539910550412492830) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1062963873282097232) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3391803) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 1117019164512288870) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925325) (lf 1135001672419639340) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 96766553096206) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642887) (lf 3260783) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 11543642156) (lf 4362543157) (lf 4362543157)) (node (lf 16443416773) (lf 9150539933640156676168) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 130855843250256) (lf 2007157) (lf 2007157))) (node (node (lf 52231030431759) (lf 16644595832) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021021) (lf 6346382606463792283672) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556701) (lf 12617441340) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 8191291214212866113584) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 828759099802173576) (lf 105562445316160) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670172895966150788) (lf 8486403086197690269736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121098343) (lf 114358336749576) (lf 8121098343) (lf 8121098343))) (node (node (lf 1812127763) (lf 3293509) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 10201333784) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376005711) (lf 7084387492795500675124) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 120956211920916) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416393365) (lf 3219847) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 109963645616186) (lf 16711688377) (lf 16711688377)) (node (lf 14967038151) (lf 125351842578528) (lf 14967038151) (lf 14967038151)) (node (lf 16980549813) (lf 7674638246268285353998) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218043535) (lf 900827138327379996) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 756690506821730332) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034775) (lf 14764925020) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513899808129212) (lf 8117459212916736180292) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 4764852231) (lf 4764852231)) (node (lf 7315365933) (lf 1144024265844047944) (lf 7315365933) (lf 7315365933)) (node (lf 1035945575395639430) (lf 1116985074618597416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605658701896) (lf 8707529810309797806088) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 83417800140907063963435012) (lf 3244369) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716799950966136882) (lf 139648446742556) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1513271053890756680) (lf 864793390553235514) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084202577) (lf 107763951239216) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10404369013426501148690) (lf 10604339230) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9224227824150620029082) (lf 125357748158536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711753881) (lf 98418102820912) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 8117360107336654782484) (lf 16712114361) (lf 16712114361))) (node (node (lf 12148088995) (lf 86870747643934) (lf 12148088995) (lf 12148088995)) (node (lf 17114325151) (lf 7084387479601361141788) (lf 17114325151) (lf 17114325151)) (node (lf 139652943790294) (lf 806241099852414990) (lf 139652943790294) (lf 139652943790294)) (node (lf 140203773386943) (lf 8191291226307494019142) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205152082650513412) (lf 3309867) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449468943) (lf 9329049696) (lf 7449468943) (lf 7449468943)) (node (lf 114912455614601) (lf 8412553061706957799468) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943843) (lf 8117459179931387346952) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515699) (lf 117659019165736) (lf 1515699) (lf 1515699)) (node (lf 1744981) (lf 1026926274868412480) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 108864805060676) (lf 2023669) (lf 2023669))) (node (node (lf 10537361557) (lf 13087801408) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311925) (lf 917600) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853203) (lf 9529876494) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 9445669799132769419290) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1026919682631073954) (lf 963865987097739310) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 106115557171377) (lf 8486529180390187106332) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 936856486645727300) (lf 15504007331) (lf 15504007331)) (node (lf 70927023611969) (lf 9445795929609149972560) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597573) (lf 141304291885248) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 107214866874426) (lf 2751782921) (lf 2751782921)) (node (lf 55531042054213) (lf 7822194198753371848744) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 1153057308252569680) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1216014783430770703) (lf 3277117) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 62126769446959) (lf 136352529055856) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925339) (lf 1135001672419770412) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598572) (lf 114358739402766) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 31337759285257) (lf 3359091) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 102266258800686) (lf 4362543145) (lf 4362543145)) (node (lf 121510330671253) (lf 1135017065582428232) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131061) (lf 130856648556636) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819095707) (lf 810731505138958360) (lf 12819095707) (lf 12819095707)) (node (lf 106115557073053) (lf 900803495874592792) (lf 106115557073053) (lf 106115557073053)) (node (lf 12839492372788973043740) (lf 13154312260) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 8781641067768174051376) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 10000343173) (lf 10000343173)) (node (lf 7181131821) (lf 1116999922857476160) (lf 7181131821) (lf 7181131821)) (node (lf 98530627489893313900199942) (lf 954855487496159272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016361) (lf 130851011411976) (lf 8121016361) (lf 8121016361))) (node (node (lf 14161191059) (lf 3227975) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409704) (lf 94568469331996) (lf 97318457409704) (lf 97318457409704)) (node (lf 7449731143) (lf 864790092018352180) (lf 7449731143) (lf 7449731143)) (node (lf 139654017663206) (lf 140747421515796) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12416393365) (lf 3441021) (lf 12416393365) (lf 12416393365)) (node (lf 9150449853405299277976) (lf 136351925076026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 122609976631447) (lf 139646433362016) (lf 122609976631447) (lf 122609976631447)) (node (lf 9298276040562678857908) (lf 7305757407988951777294) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12953313437) (lf 85771236016156) (lf 12953313437) (lf 12953313437)) (node (lf 4228341791) (lf 7084324429206577840156) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001951) (lf 14899142750) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 8191291225207982391364) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 10134560903) (lf 3195163) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 1035944471856726100) (lf 130304812916909) (lf 130304812916909)) (node (lf 40136939708425) (lf 9372062974519473537064) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 8707556831907562078216) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 109961766567966) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712332) (lf 8486457139288823463994) (lf 1712332) (lf 1712332)) (node (lf 7584194641) (lf 122057602613296) (lf 7584194641) (lf 7584194641))) (node (node (lf 102815008776339) (lf 13087604776) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026805) (lf 138551887888456) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117010369560772760) (lf 16577003528) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523849851) (lf 8781587009179482718228) (lf 8523849851) (lf 8523849851))) (node (node (lf 15369412771) (lf 900812293779554344) (lf 15369412771) (lf 15369412771)) (node (lf 35738222010417) (lf 864776896805077020) (lf 35738222010417) (lf 35738222010417)) (node (lf 1144036915530088606) (lf 1153057303823384590) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881518900173848766) (lf 8781641079862801956934) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110511187370119) (lf 3244337) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458762415) (lf 136352529055840) (lf 131404458762415) (lf 131404458762415)) (node (lf 13490495625) (lf 8412580083304722071596) (lf 13490495625) (lf 13490495625)) (node (lf 59930565189677) (lf 8191291192222633558024) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 2080579607) (lf 3539297) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 11275206696) (lf 2023609) (lf 2023609)) (node (lf 51132995510293) (lf 1144019866924875840) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 129755526299716) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 14228676692) (lf 121506572230805) (lf 121506572230805)) (node (lf 33538661785629) (lf 126459138850916) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846151899) (lf 9932529684) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492541) (lf 8191201142220318539824) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1026919682631073924) (lf 864790093830291508) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 141300197728433) (lf 9150620974244193681436) (lf 141300197728433) (lf 141300197728433)) (node (lf 6778806341) (lf 1071964475467087940) (lf 6778806341) (lf 6778806341)) (node (lf 70926889525345) (lf 9445732885811436437596) (lf 70926889525345) (lf 70926889525345)))))))
set_option maxRecDepth 524288 in
private def p43146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c44438a2314d60edc39480d3133d221e24c888711be1eca443c499110e1ec446fc60709be120a443c4a10932221a092c3150a4e00b44e68551067a0cdc4ad83190e9200844ea845713b204944d34887830e16aa092c2fb05f20bdc18c82c90e8e0254080812514b2268c53587f7024e299c4298765106a0d6c4468a15105f0edc17a412582020b243a3809509c61ca4069812510a6215441a882f11c6221c46f901d05b2140c1ae835f0bc641cc50d49d98e8e28b451889a109c61ca40698101024a214c42a8835105e238c46f901d0bc6140a4eac9cd0eae0cdc17d82d50e9200ac00c89d503f5275e4d4885493ab00ac00c89d30be211c430a81f50d2e4244550908d146d274617d82f90fb61c2431349cd866e0c54293874912b627343208021005a114417d89d093a717c431449d18ca62a4c31485f10c9a2a2a4e6ca291492202c52749cb914e26a649e8886934b1dc43ee49a3840a080c52f89f50c561af453087f514cd267e18c82c9043e40c416d4885906a223417a43158e9228bc3ad8337062a152c44243158e9228bc3ad8315067a0cdc4ad8021003202344d287490eb60cc419e82fd05f2126404a8093005a00a400c80f70ab610c44cf8a0114b2268c52480d301fe01cc72689d513a5267e3a4875b067a156c198833705fa0be404a8093135227344ff899f0fee03fc50690891395273600c8499005a10c401487490eb60cc419e80f7066e0bf417c80950126274451689a11452034c07f807313b227324eac9d70375274600c8499005a10c401487490eb60cc419e80f705fa0be404a809310161fdc50c80ff13aa27448448a6693ab025404980ff01a6275452b89db00e627660dd8e4d13af14dc72749d58eca1f742ea89d6935300a400c80f70942126404a8093135216a407f8a6914d6034c4ea8a4113b21fdc0dd85d515652756401859113aa28a2535ca65100628b2534ca0b100627fa517c02b0e6200644fbc72d03f527560398e52862b0cdc18a89a58a8e22165178a69101629b218ac885066e0c545168a5910162982442c331066e27fc50088319016281218ac02900320cc419e80f7066e256c0108729110a286406983150a9602348418d64862b0b2418a8a2f10622752442c33705f60be44ad8093134a29ac51789d5110a080c4fb82910d7a29b43fa8a7094d7256c19b854b14d628a43298a3694d70064010833d0a9602344ad89a51432034c3948029066203dc18a82fd05f60be43a48095012600b453587090c52240c0dd8a6f1016200c5098765154129be5248e4313a5284e40187f7144a1dac55949a5942600a400c8331067a03dc17e82f9012a024c84c81bb134929ae17c82f7012a0d6c50c80d30e520c545358a25150a1fd453b4a2585921fdc512883182460d7c42c82d910622222535c2f905ee006419887570e9200ac3ee85330e2a17c40fd4a19867a0cdc4d089a79346202c4d34a13840a425c4428a1313ab0be417b809514320d6c3b8876b14e21fac53749a5804200644d28a6b13aa034c2a5808d149a390e0398e42a13300a400c8331067a03dc24c802d004242644d28a6b01a6152c29b808d086229340398e4d1c9f11747275099840a425c4428a1305f20bdc250809514320d6c3b885d694270be417b80950a9619045248a130fee0d6c3b88a56a12f0cdc517854b0c8228a2442c72905920c541db835f05ea223441a888505ad40be17a902f10a54256395875a9cab1c341894e4b8eca1c52721c0950126390c72a81931c95424e3a583d50fba1f7c386827b06254246848880b0ffe2902848ca3110022a0251eca3d101629f2847c119062542364018a76a11720c442c50898baa06ea80cc2cf2031421e167874b0ee21c524d4c9a31352200c4d05085827a023280cc7712031420e0398978a1032514471507f8eca1f6a146ce371c66116c71a428b85160c1c146507d827241ee0c281cea0f3074410d48519232214283bc57b02c51eee0cf819b02ce0b3c1aa870106251ede3dd86f90f6d41d6167876b06b141ce1678352a0e30ee41f5c3eb05ea40bc452506f8e9a084c2fb86269aa734146a887eb1aa541b60c2851f0b5541ae39c8614880b0ce411b43f3880a0fcc18949038a6e114232cc8b70cb220ae4158902a0d32424833c92711654196199823720c70c1c20545318e8e14c2830c92f1121114e20b8452a0bf0ccc19c81cca0bb1f34361849f0bad416e107862aa0b3024c0545057842e17c431350558126029c054808b011204541e98339203540ee232903aa0a71b848265051926a21ca827c40d0c0600ec212504d8c061a22825c91911dd4126275871490ef20ac43b50478ce21292822c13501e1410e2be8714a08319c43504875926e21d281fc271013940f62c084a4a077014403b50398cd609b412450378a5a1bd44729035927a248245dc935117540ce3328688a0630bd4442902f928a2232816c231011540ae02b809c89bb12ac26e502989120922813c935108140960988312a04724d442e502190be24dc421501f85e20bcc1f3501d89c614b280dc74d041e0c4a80cc3d106b5405e1e8877106ad40560ec81eb0069404e1dd83eaa023403c6a6864718a9403e317863518ad403631786331a59402e1078626a0130c5c164837305ad401e18b835f07c932ce1528297196540160ea81e30069) (q (ReplayFast.packedGroup 6 0x43f625484daa1f7046c07950f98fae176a87bc041028208cc04850f58df61c243dc50f38f9a1b0a2d1c5a3094943c639587b8a0db12b483650ef8ed60d52863c41b0e2921ce1a190c7071221cc49a889ca1db178c2ce50eb8a3e03ca863c489218d43a617080f6a1cf42340e650e5a0a2241286dd0db1dd1438e25484dea1b7436c14990e184c62c5a86fc2231c69437627b859ea1b7096478550d989763a7286bc5110b554356439893510f523b649b88ec8717005c012838aa1a717ec21b50d18f6e2e32867c343168143363a781cd0a9e051440e83130dfe1ee2865c22300ed4326485904b0b39431e1a1824aa18b15d485250c38aea176a860c3e104460ac285fc0bd20ed42f604990bc87170e2c16a826303e942f602e80a6a17702f42c08162a173135c85bc2b1216b220446d50b38e9e1d2c2ef50b1892a42be3a7874b0bad42ae18187110c4d40c63a5875913a1196632c8424899742ac81884cd09964242855d031096e12ec8558efca15b061c0e750ab892a14dc2ec81a91d3542062388902a06340c425a90810bce3c3a840c4b51dee12d42568f06a06312d425d908120623a7425a84b9092a429c78648639232218a854c5370bad40c68408537210212e425d8495092617642eb87cd20623a9c238806908a140c625c84bb2061429e0d490a58f9a176a851c7950f421c52850c06308e6114a84fc2870d8d42763ac8560a12f085c1445081896a12dc26684cb212e420284dc1390a3203ca84cc25b0575425e8488f08a12b04e428c80bd008e03ca848c47116b542361fa840706254226249849921070b4c1688034a10312dc77e50618eb21572440c8f7110140c60d48f429eff06a42ec4f7d808e12b428f84309ecb068c0d38312921b23dc4864f55809210d2798c49f0bb126963a583d113491f763a587dc9ca7010c23f84349c9f0cec11b4e4d859a039419782ec86a70b3c1a94841908224d441b4e438272073a6b2c09501262ace17e82f903752346468849092af22c446a4353879e0d4a4a6c3cb08150ca64cc83291dca260c3ff89909077249c41d4859932a1fec4c14329880220c42518499133225bc42c81bf06520dac1b7896b12c2098c0f7869c8653255c20084a1012a024c7b28f310652064c4ca8f7f102a176a42cc9831332128424c85af12a216541b88f7c86531c643a08401106225bc3b087e3012a052c4a881c3129a03fc1948753125624c449e88fd1276216409180c9031616241a18788955f0a1c10b86be954f210c550c937120d28663f18a1893971cbc3ad43498596052c1a4494585960d224a1c94512850f964e583e4953b15c40c98150916324dc4584a9991762412545d06908492a1620784c100ae110404d8a7d917e249c4224a77830e16ba538c8f3126a234a455c8ab115a250244ac945112929be39981fc94db0f4c1434a6b872a41d2534c20f0c510f8e45383e291bf00a400c88de94cf0f1c53349c993861fb44e4452f820a138c2974a19824a286451689d494cf082c15b8286943328640924a618dde1b9436c8ff494bf050c0444a198666264450c8a578e92425250cca191329292654e8aaf0fe629f2522c48109b5290629b85d8947b050c0e44a378a0a1c52518c0290032286a517c1850b5528b63a4833b212928a61ea86c093ab28a453b89d5153928a651e8a29100a28c2514c807101229da512c30705f208da3adc74906761d6a511c7490eb5286e09c80f0943320144c1492981d616aa471c92911c5284e0cc82f520c221b24ffc9ff1305222e0b98eca906720cc44542d985920b62508c74b0eca1f624d9c9b3100e26fa506c2cd073a0cac39b82ec9417194450549d38e9a274a494c9451251282e32a8a4e940b0cac20548a9915224b6497892c94031ccc3da49ff900a1fbc5534125824a260c402899093ef049c845893093eb00ac00c81f490630254167883093b71d943d949d9859a0cac17649d5901228da4e6c9cd15021ff451849cd8ff6202452049a78a2a03e24d1c7370f69268639b87650f69267e41988aa91bf04e4079488d8286021a42bc5f10c2920d6497885690630f141a94125932a04941e08a010e9220d43ad8337106227fa41ac72b14161ffc502482f8e921cb44e982fb0eb50f063a4873106621d6a092c7490056006416a812513ee1d6a18ac0d3024504964ad831905aa0c543a387490052006417b82f9066e1d5c19e89cd0aa203dc092882f145a28c44d0872901a604044468a110782291446f87650fba16d480e88e3106a247e429812291bf28b43948a310942126404a85a9148216447aa8345133d0f063a383c1133d223604a835b0ed61dc452087e9148920be293802d0052128427a82f905ee1d1c4d38101105e296439480d311be1c244468a1b0ed6421c54087eb1509223639487471119237e04a835b143622361db899e910f20d448f86f4905f040417d82f905ee0c643a38527012a202c3fb882f110e0d6c53081010e8e1ca40698123144a214c3ee88350b6a238c80e488782021d1c384888d0c52138c0698439024614bc8408852905f1fdc0168029094213d418c88870e12223439480d3105e421c509488d94d61d94533482f90060c64164872901a6048c51288530eca20d454c8a23111a08144174887805a008422b8029094213d4251809500560d6c38a85f91006) (ReplayFast.packedGroup 6 0x58a27ac41909e910c620a84308fbf1d2c3ef40c785a6031a176c2cd05d918a63a686288c5b1d3431646258e9a1892804c7272011402e3a6900a8c4f1d34313462b8e9a18aa22ac41708a9114620b84508bf3106c2fc442f882a10ba21bc415086d10d620a84348867105421940ab812602aa053c093014d150e3a785428a3b105428e47078e0e42aa7bec4151ef904963f1812492331ad42e7891711eb246447a421b8c46086a8b7c063026a00fc8b6c479011145ae189813705c203c28b4c8b11071147602484ad0a3a184c21b48738af221ca8b3c41708e23df28b2c235045a067c0cd8312a2c704d401f91618462021a86bc4ad21ad457e031847902860104044515d8aea290285fc093217d456e13c9078814b024c0ce90770396008c06083f1080602948acc2790625246e47b891aa2af12b420a8511086d45563df86b4a2a715d47bf515185021b028a7c143039d440602184ad082a144423f84309fc304d47f050db88063fd281ac04503f13fd602f8ff49fef0fc413f82c29feb01841894fe19fc203ca7f8c11b038d3f9e33086b49fcb15d42ec4fe18046021a7edc4251fb341a43444fb3828608c40474faf80ea20fe451883e9c271184269409188c6134a047c08f002e0242266c415095a1444024843083ff13340ff8ff51f65382617a86f5206a223a0ffd0db096a1b9c7d741f783fe00740fb40a98126019c14180a894c31ccc3dc4907835a0c4a439c5770e29133626690db10e6241c43986e11fb1241e25e86e11fe122ce88084bd097e3fca439c4b5096e1b9c7f044cda1b606a42668fe7096a12fc53088730f6e22cc129829304c62c6a439d0db035213347f384b5012602ac25f8a61050a094c0538027052615d42ed826312021aec25285a71636436c2668fe7096a0a4c13182531fea3fdc58944cd812606a4055826521b61334704914f214a241c1298e13116616041ed8de51c2205c44394e09835243147f244cda1b612d437384cd1fb63824709514fa1b63f967f28fda9ee321dc432489385ea22b444944cda1b612d437384cd1fb643140dc81b320e63dc41a18b3aa1e3207c878882090bf24dc42f514b805e03da8a3c5090a361c527fbc7ff1fed29865308ff89feb1b8486d4fe79fea3f643778fe69feb1b943738fdc9fcb12fc3708ff49fb73f6c7ec84b91fc93f6e36786e71fb544ce20a84a70861436e86d84c122663a6489990db228e452a8a6c22300f1452e25e8eeea29310642525147a2660e2c86d8293228e452489887b704c63bb47788ef504aa1df464f5149897e3bca7d4c415009210ca7d3cfa70efa3ea28a3d0e3071542ee04a90baa02f0b3c80b4485807a121c24284ff0b3e108c477c8ef123222d28a2c5750b55450e24a854d09b5450619981cea27f3c6c0b88ecca17f067485f513d8ede1f7289dc7850d1544e6253913788f6136a630c9a50d85317662e8c490fde318289ac3d5051144ce149826304a62c5a898d0a7225f125426f512d81ee062a895c05d007e021a869c7cf050a1b0a864c489090e1e1486450cd8e1219e431486c69fdf2d445a287ef16990d5e16783568717436c25a838b1dd5384e0d48e128717436c26084b507163a7a7f5c143039938661f083889c27024c053806500ce1f3448385dd0e9e4232439c8731bc922ce04980ab050a029c03280671c26385c70c8feb06261e0445984071fed384e04980a700ca019c3bf87851c2638447f7908d120f024c0558285014e019403387cd214e17742bf90cc9167024c0558285014e01940338e171c320c4c44fc14503990e2e86d84bd096a0e2c0d48f128717436c8958093097a12d41c5889f1e2605ac788817102e63b2485d8eb4913f227c7898f150aea431485990f91e32094c244877f0d16243c45988839146220a480c1cb038e0cd420548b39b5a05ac129809305260ab41588265043a02b40118017004a019c032816306263b24131816d03ea0b8475a489f87c23c4c8968f111e3205c485385811d910e2e86d84b51e2a436c459889f04a6024c1498489071612d43c28f10913f12d425e8f13096a44ac8628f1504a6024c149848912020e2e3458907121624dc48c887d113e0ab41588265043a0e2c0564901896a1dfc78c48b3a17a436c25a8e3721b612d425e8f1321b644ac25a8253225e0f841ed91311e2a436c25a8489090e1a2c4838909121624dc49389191072240445988ef1e22167c27b8f190f9a429c24d84950afe434c3dc873304461194827903b1df200dc21b50d3903a1d441118465209e40ec32e8ef9006e434a898c4b522621e1478a5131896a3c42897c4bd096a3c4c1f084b5225b431478c512b897e12d478b512989d21c52864d0c90d15449e111903a9243248437a512582aa003c1264f7786863dda891c02503f14486811889ca23f166c88ec8ed11a94466483893711a9213e256911880f724dc427407980f6000403c511b82360732545d04d0c062a2a88cc4150b521474285910ca22f00e471a51158166055242ec85d126a22ba473c92f11cd444e105828886ab0b3c1aa5111867a0c4a887c5750b5d4436252910b8cf219dc38a50cb88da432a884c0b306860552883c017004a098c0fc5105882a010c23f8432a20707ec1708312a2033f8c7ed84c31fad3f8e25c84b71fc543fe12a868a93b715d486289db0bb5))) (q (ReplayFast.packedGroup 6 0x14ec18952b980ca019c18952b7895e4a62483c049092a16142c1919b086d23860d889069197238446552b584ba07da959c4af0a3210c2958c02503f54abe44988e8a55b105c82352ab831a026a842c03f210942fe0bf90bea55304b418952a780da0c4a952cc1d0ca2322a951c03f0a2a04f407952a1879e0d5294fc53309e94a76338903d812a40f294dc3cf11594a663089244a52f013403a52958bc61662949c345068e3822948c4c50326027a947c0f10e7a03ca946c1a921794a2e05492899eca42f2943c4bf0c3610f2942c14322c14a0e33a92818ce61c5293fc6a3094a1de42b2859ea4fb07d40fc860f05d949ee1f884031fea458293cc44124ef099493ac6170d8149ce02184af0c220974118843703ee07e439e8025010e04d40a082eca4e30094043526f90e61c5433a84a4a4db17ec212526b882a12bc25252698cd6231a933c9d30d81499602280f2a4c714d427a4fa9895e3ea2930c555039d490e2629242a4bf14d492ec0bf09e9496e01781f89f5318447d45035a06a0bb292cc94b106d495e260861b04ee03ee2208a7d205503d607d801b01e949560a281cea49712c430786092495494e3cb8714a4a30674056524f8b061c528a4c7a90f2e21cc8a48714a49b06748d7524b90e616bc2d58797146d49261e688aca48f19ac44752458ce20974350509b808e426a921c19301354906024861122ad48fe2198431094a181c30684eb0afe1c5291ec47f011148ee3598913122a21d445f90392473002c22052379fc6021a91ac79d0e2948ce25892318f461a72917c4af08e6184485551f78086050c8fb522d89fe108a8bcc25d22f148ae0248611086d48a64118821244f1d943f0522587a21dc43f0485592222152911c5f10c4d488640887b4a2e7131c8b9518d897e463290fc19d0315487605380650625486e28c8436a4331de42cf51b7898e46da90bc86309214856111846b00ee45a4211521380820174908c2311119483e2b888d110ce0542906c6750ce6482e28385170e2945e60208231057e3fdc162827b22f240960a09024a413150408c520788b2297a902c8bb115d480e29d8118a403018c23c808aa3ff074414851fd895e18343528735086d4766021851923b147ee39a87b4a3bf477c8f951bd807a46f28fcc4ed018d476e01e91daa3ef11cc0318088a3eb1f342eb51f3816605bc0a851f1862647be0878113006947b6813809aa3d7218c8f4c8470135479e0cf816723cb22b42d751e38e7214928f0c77d0dca1a3a340c4ff007a1a0433f859f11de465a8efc85d232d4776457856d111d476e3019196a3b311fc21851d7a04202828eac0630069429624f90a4a3a71df4372868aa3a3152422851c984aa47228e7c537089d47361ed911aa39309ac8e491cb908602728e4c8750cca09ac46380130491471e33288c6a38b45a421251c38286023a8e0c88f120946e68dc8248a37f3fd404351bd8d1241a48cb51bb849200348dcc87911a146de026903ea36b10240e251b3881207328d8c6450c8e01da8d7c177230546b636385dd0c2e11162938444a35709f41aa51a98ace23428d3c1d1006946962b68152a347143c38a51a188120b0a8cfc047086d46760bb90bea337182c3098714a3331604852519789fe109a8cac1311fc5464e55088c70b1e1a2a8b5c04522d5464648d86b2a31f15b488a518d8c3611028c5c44123131acc8c3c91b118145860209160a30b185c3de86b0a30702f40b150db87e2436a8c0c28120b145fe0d28312a2fb1994447517b809a026a8bcd0db010d45de0958137062545d614080aaa2e7013413b809ca1df013404e4c6384da318a866c069015942fe05e80f2a0ab1dc41e88354a03b09c4815500f83262a74004809aa01b00bc07850078cc209c435a4fe3845a08d41894e1380d2029a4e8c313113f100c44f494ba04e24f6135902a9277013449bc26b01391eee04a87ba8cb3103432c493580ba4152497c7012199249e25a8e12812312d4048452f8e8e14ba492c74b13a1108e2068422884f10342134421881a1082212c40d084914b63a3852c92471d1c80e47538e821d4a3e2c7430f891f0e3a187c2888b103c222443d881e10f2221c40f088511062078440924318c480742d78c624032164c2c905ad0b6e16482da887f103c21f48fd876e401a459c177217d22b616790ee914722cc25a8fe2913722b444d486f915a21ba42dc8ad10b50bd649782f4905b228c41648a19146228243cc8a310f1219e45188669097228c42548c7926e231a00ac9370029238647e88e0918b23f4462486991fa21a2488c93d124123de49e893a912f24f444b48f391ee252a414c927105122fe49388be911f24d44474825926a2092467c9351221233649a88f28deb249437a48cb92461bd2248c8cd092123264658490918f23242484891919e1242447c8c709210bd644882f4904f223c17a4015904e0052416c82d002920a64148014904b209400a5171881a11ac301803b1fb540ae260902aa157010c2194e53882a394a534c74d14d141fe3a5907e9eab10547aa5077812a41da82bc74d20ad416e3a6905a82cb02540b24161812a05820b3c09502cd05a604a8168a09f11ac8274457882e115a227c417089d02b604980ac8fb31d2c3ec435b859e0d6a1acc2cf06b11f863a587e08fb71d2c3ed4163812a) (q (ReplayFast.packedGroup 6 0x4f8c62b864d1a914f8e32786550c92313a9f0cff501194f7e9ef93e11a46192c69653e18c8e194469253df987230ec3218c34a7bb1bb449353db8036005c08c53d98a86111c2b153d78cc212e444753d58dce13522e8c18d0a4e17429e9c18d0bb14f46458922ca79f159c25b88c6a29f10248a753cd8a8e11422d9c057088116b62d684950b654f2e10b93c987a60a229e3c0890116082c81253c587fa0b029e1c17b20ed4f0602b843ea77f16040d085d8926b010c239893481b7463c06d836b0b3d4ef63c2859ea3e715b48f953bb91de167a9dcc401039d4ede0d581cca76b0d0c468887904954ece09b8403039d4ec621193af91de166a9d6c19d014d479e8f38162a757234c26853a982764e9e16f80f0a74b199412653a380a210fa9d0c95708451a9e1e081f48d3f1a7c24b86a6a73f085c313539d824e17ac42dc85b11fd4e6e2c08164842300d4841821106254e663b3876909494ace023847125654e5e00b802503f94e561429393834e02aa9c8c26d04954e3e22d84d0a71b105425684a4a71706ec9c4c06920b14e1e3af87c2a70b1fac1de83e6a7070eec1f35381894e42aa9bfc3a71c994df639b8e4ca6f712dc2678a710b954de63fe83230ea622a645483e6a6ef413c8b890670912235c26953758dce02429b9c4bb09a64dc646e809ca6df19c4351536d8eca1f72876c56721d94c5e0c98571262e026a9b5c57509494da625c86d309a54cce2079332a6cf237481553658bc2133a9b1c051231a1b4c9b0d20f01214d7e1eb87e0a6bb179c36b84cea6b713d494053598ef216a29abc65f0ef21a8a9aac88f120a1a2a798cf310bae0f5c3ed52e3a5c6460a9a9c1a9039902960bd80a4a6a3127c350534f82f615ec2d5534d893e16aa9a5c5050a264a0a8d1c52323454d2699884d0a68f05140998312a3db47b441b534589224d0e8258598a68305dc0d09182a5031a9c350876725014cfe0d480a6a67b10240e7533b88120b1299cd1ed11a5237642588dca66f15b499ac88f11a54cce8c6866125f14cc641f88dca64f1994993532d8f9a1772993c6df00a212d449388d511a6235c55088bb10761a24992d325088102c6241804901614ad63d185a8a327184495a4f3f8c22097421b920d0d4102c677580b10906116476a8ef123261b4c79f52af8c221a828c9ce311dd6464c7745299899e483e45f88d6a327014425a84d311a622ec8c68f3fa5323bca05ad18100ce4ca2058c48308b23bac0588519086e17ec28c86df016a3ba425a86650d12243446d84d2816b09446cc8ed51b2a3ba47188139081e12d402886651e7e3a6405a806700464ca40798ef3030a05dc8c68eed1d863ec645e8fad8ada231a79fc6651c62014425a840f0dbe249c46a88d3118e409c45d8565013610fc0c685c50a4e176477740b1a55e3bac33280b1264e3abc7758f3f0dbe012c76a8e991dd2019c2078fb1099e23544698aa111761a248c685fb1de6455c8ba91931f593ec62078d951b323ec477991751eca3eb4201814502d6073a7d8c40f0c36463445e88c1118e246c99686b09f5b06340d4819d1dde3b0c7bdc0b3241d3cfe25a84b709723ec47bd8f3f1f5a4cbe0d4917481631b7c332804b04a202c46cc8ed51b2a3a647748067081e12d49948ef30c36463445e88c1117e231c48d86b1265a235c267532d8f7a15942dc8eef265706a42ed5329a2ea0a047b28403045e0aea957ceeb255e4c9c3328eeb0dbe4ca476a8e991dd238c48c0840f00a23bcc8c688bd11762a8446388d30d121a2c26785fb0b16455c7765329896a12e47d88f7b23023cfa993d3271dd5464e7748eed081e464a993c4bb0cca3abc36f84d311aa234c46b8aa1117620ec3448ee91c6201442208039264b18d481d52af8dbe02c405ac6df0cca3b5474c8ee91c62460425a80511de6463430d88c112364b0c35940b1897619946c98d971d5e3ba4718840f00a200e426988d511a6235c4639027117620ec04d843f00ea171408f809d04ea09cc11c8015016a02c4957852ca6470aac04f9321a04e21ea98fc00b25e5443620b910ca63b19947edc40d0c061b847ed531b8046023298cc6710d8543ee45790faa62f212c46850bb836642ea98ac23304564014989c0bb06254c468c88890a61f19949875217a42e0552987c6e122e10d5e3b58356a25704f4895530d806a037c0fe505384aa414a985c4bf24d14c2641f8076a60f06dc0535305804603da981c8b108494c062f88714a5ff15fc2be92daa5fb199412a91c10d114bee02b84c101354be645f88c8a1f700ec211807509ee43ea97bc3c10ab94bd6138809ea5e7199412a8248a5e31994124529b82ce4a6c0b1493580c6114c49a8450a5df018c20b8479120540fe263903e929748b44a588aea5db09c48158845117e4632975d22d115e409c13b902aa5d316bc2d587350ece1c52973c77107a21f6a972c18d22f54b8e1e78166a45b00f491652e18cd61aca96fc06d0c4e113a96ec5850b064b6e303860d0e294b6641b92d79176463296ac6b325a7246c42452d18a2211c421852cf8986223a829c66520a54566053915920b14b3627a8714a5970cbc17652c98a563822963c283050a0c4a8acc3d322b14b162b284a4a587099482c52c1894a059c3b98354a57f15d42d452bd83be00d2874c57102a104fe09f90e8a577) (ReplayFast.packedGroup 6 0x548605e8160a34f105c03691a6aa3f14e42ec551d885a18542588524a70b1f7c4d283cb075d1aee35d84a491571d7c45593848f131d843c4551b8e7a03ac96549c781ca271aa8cc39320e9545e4968752955f128c0498aaf0515545608a81ba87cf0c8c38c83650ec20f9c455c8ab0f0d544e38f947caa2308c40fc550f87aa1f7aa86c3cd06b548de1e686c2928706940d592368f87250c3e154d1a0a2408c1258247091e003c0aa48f791ee24aa17ac4c729a1080610082f4a6f31c649bc550b87aa4db2a84c9ab0ca2270a875c7a70b5d292600c802921d527fe186829080ab27fc524405380a6015417a502fa05e049aa83c6ed09a5541619882eca4f3130493c550384c21a92540c4a30932097435149b39366270a52cc95b0ca226524dcc9b91502165c52c5501a2321a2a4e3c095138e062a9bec7af0d452996006809c938f03942508499065e061c176937d0e7a16a24dcc9b90b26165453249b9937216444e354ff930a260c01a494d866e20544a654fd88ea13829e3c3d3278d53ee28a855aa9f31f440d585daa9ef1cb43ad54f58c922de2a60c56d068653047b89390a9e7249ca4e88d2a9e309ac9b354ef80820b7411981f4a6cf4d9c49354ed85560c7c15654eb8f5a1c52a74c53b0c460c4aa0ed027283951262629448a9cf09aca72c93726420aaaa71c7152216106c9b554e1a04e234c23684d2a9bf019c144438987c20e229c8c66b2721530e02884632986024235bc06911b61adc48d848f0d615346a68809ca8eb14dca3a54dd80ae4632a6dc56d2981536625c85e70f024d74a6bd11d0b39535624e8034a9a70a049c45335a66a133a891c01722455346424891b0d69533e012906f08a5462625f9189292d53360318452a9972de432a8af8a99317c431254c788da531625d804d09a6530e9988076a5b3017482c50ad80a2119496c903a87131e041c4448d87fa42b2245c48b00221234a60834310ca21dc12654c1868605c40aa54bf8182066c0b154bd85ca07d285dc17d217552ee0c18401076552e611581d103e952de11882c4a8ef19aca3b54b58c1e182438a46578ea20f0432d8657043a17ec0fb4919814e41640c6826512311ade46d88d3123623342e785cb031a149c056845704ca185c35b54b3835214dc05684570bba099430b87bd0d6d52c62f084b709a9132e26984cb09ad4d4624a9350a95f010c21a54ad897248b44ab935ca9570b2c1df8892a9530e843db53258076235446988d7116222ec41d932508495276260949ca94f12e426949498ce212c49b5913d09491f164a487c4a94b119ca00d401283149e602b9027117649e404e54a383f207dc0e982e70e295286332825706861244448886310ee055400793a4a93f00ec2348422a93b22ec81380572782026ca4dc52727a5526623a84daa92f014422054958c06523aa49c42311de1662a48c0a7039a0194033908ca91f22dca46c90d0d0d522e0ce8e12a9131c3c37d9489094e1492a44c70f0df617c42198524a90f031427a5081882e42029e5ce1320b214dc9e584569207105c481548587ee0af2a41c7a50d3d52061fb947f845e0b1295ac575124712c495a43158352384a178c31b062904a60828922824304a41788120a8fb0c743a952a780d64a9aa3dc0bd24c951e61868236a8ef1efc3584c73868631caa3ac5750bad51ce02684bb26934d2403a5471827a158aa36c47528d951be017801d01ed452e022914b03f951b629b85588a07138c281546b91b21342a34c4170949509e02684bb22f62104a13546780d21142a32c6e909ad518e5699461959a192c55e545f88e210baa2ec46909a1249649285d6a563005c958545b89721b6c2695459895a10daa27c4bb289d4a860b392a102c5515e02280f728ab00bc0fd545386c22caaa28c4c127812ad655a8ac101a62b22a27c46709a5513625d84d0a89715ec8d75449832645eaa23c7a90f3e3caaa22c63116b1510e5aa8b63083e2dcaa20c18901e950fe38e8752a87b0f5c3ef543ba33650daa1ccb3116960d7c59e5437809210daa1ac37906fe0db465b4c6598ca4fe45dd835f177d4fe6632836306d2319a61dd3f9187618dc61b543384ba4dba8f6c04d23da01daa18c2571d9d269e16682d3134d31965de8c6506ea31caa17cd871b7a064c6bc542d830e0eba63cd42d190631c41af8c78a85b50b4639836b18cd50b61b2837718c950ae08481ba8217042c0838034a853061428f804701f1509e234803b00e9509625d809ca8472bec3288b80a80b39aca028e6ca843061ca0fc7a70b59507646984d2a01f408c81384c5201d506e46a84d2a833180c2338424a82f21740a85415809a015c71a5169a2d240eaa09ce9501663a4aa08c1110069503e24f940d8e9a1d2c363540b809a0262a04c29b040641c2a03c05709820282a02c46b08ca3ed2735c46708c211b473554038976134aa00c95709a54ffe01e8422a7c7134c01e93a0a7bf4f8c9ef53fd893e125434e4833906625025fec63f17f94fee44a8938a7f3194431d8d2898ab18e4327865318a94fde25a84d29e6b12ec79a53f5893e4fce3a6874b0d7d4fc60268076a7df11b40269372a7db011407853eb817603c290ac03b24294dde2349376a7d302cc0b693e7a5224f968108a9ca627011407a80f3059a4c4a9f1d3e327ca194c3228c50a7cb)))) (q (q (ReplayFast.packedGroup 6 0x2e0290bc571242d59ee0608034acf30b3416881faacef154c2d44a918c2a1ee43018785152159d601e94a4ace7180c3475671807a13fcae1566f89a62354458803d283159b63e68820aaaf1b4caab50b589a642d4155566b8166485ab34c64b1715599e5c596658c7e2e1ab31c087204a598616682d10dfe1c4430a81faacbf00fc09680bb01e559768628f2aacb708cc1158312acb31994af0565782fa059ab2ac5fb2065308e15082971845594e0848312aca30b849f6564fabc6234ab26c61b1a4d592e09680bb0231592625a86e720a6243446d95d4ac8f09948725645807a1092872c6030cca095487280051fb1590e48d961cac8315b40b894a0a1cb414c87292f2ac7f4464829563d89ee1082b0ec66b2c3958ee01781f4a8830b94a205639850a4332b1bd637219a0f241eb881cac6f0f541e3881cac6b096489d55cd836657340b456338efe1a2a819c255206558662339618ac6318d4155562f916e2434829562d84da1ad2b15c6610d9e4d52450c68b1142243ab14d3d711a5589e0608168ac4b2a8443e5623817a05f49f656218af60592ad6c5812b59587e97484a4a793384c9e49388ac3b09b4359561b830216b273ac45d08d639d2b0cc45d1e09585e1a193a4ac2b11ac71b5613ac2216ac3d68872ac2316bc2d6851310e5583e049805d0082420ab06c27d01560f2416052bd83e64af292dc01b24b5582e16682d103f9582611782e103ed2dfe5bf8b810c6e2e0a983c065260d581e3a5874f0352177ab02c2e503065802b01c417090625f2b00c3fd076557fe24a849f0d4545660339158abfb01a470981a322b157ee3a6874f00d2115a9d7c19d02c9479627f93af245941de0ce857b02f641dc0b2802323ca57e613e81a7015957de916885d23e53ff625c84b71ff957d62f085e71d1d57ce2f085e71c49044e14095b5272a19c4361811305821c3420487dcabe3097caf7c7af0d3d06de2ea855c825f01940db8539017604bc08c55ed8e9a115a937c4b124dd57ae258869d093e16a2af4c4b90da6133aaf3c4b52bcb014499255e3896e57862b8888eabbf046c10e8078a59f159c33592ceabbb08bcad74f758ada159c7ba55db859a0b3c1d855d985a60b3c0b355d7821e04249f655d588b6134aa83c4672a0d574e22d93f6aba3179426855cf82f6067483b95cd8046029aae5c233010d572605e817d008a0b9407c55c78e7604e4965524f8b0a493aae2c5832969570e211895792ae135aae0c495093e1a92adfc459120556f646a94b0ab77067c8d3916aa4cb02f40bb84f702724992adcd3ed0aa603e2adbc5350e2956d60d480aaab67007c01981f4ab631ebc1d755af85ba07daad6c0bd02d156ae1d695a982f20d6a90ecf652439044e140867122a2460436182bf058202ac08983d70666406aad3c5050b6156963a781150625568e3d2936cab4312c43d78187221d45562619154ab3f186c3688d4f8f7e353aacec4030589566e36895998f7e2e3aa60d53911a551de21289572a89502617281f691571fac4555317863e50228efc4c5262d1c7e01e91de8a631c7c298538594224e12a1ac25329810f9e3fe83e6a7f3130ca3b53c1a86a4fe29b1c46d26c54d7625c935c8d03123c34050078d9e401a987c4c1278126e60b589b88917004c2454c5584aa4c3a61dcc5518754ea601f93a8a41301ac9045197807a465aa5cc041297116ce26085b2a53f15f494f5199834246628c7c16f231d3f667ec8424837306e41ea80aca6ff1cdc9bf42e78e2a0b9c0fe4b9597262d443fe8b94ab27564c269537d89624df2acbc3fd0589513e376944ea06b40d40fb559588ba463223bc06308ee40b2ac9c957084956462bd817b0b5d563e1e3828eaac71ebcab1558d88ce10944ab9368ab17119c9b45589920a1a32ac3c58d0d0d56162b385cc94e329c42e7558382ee067ca9083c5039156061fc81cea1f720dc87d557fa2ee03c2abec2e501e955ee01f8135233928a651486beaa230104a885579915e1092abbc19f07e2072aabac5f120154e9e8bb93a6aae711ec266557188e21332ab7c143091941b6256851f20da15dc2bc943aa97b0114a5e54a58dbe5292ab6c5e709a955ae8bb93ecaad304d49f6556788e642aa9c0c47d2701559625a8463292d558e2bd81810b6155864ab84ceaabf05e41a5819f02c14656aaf8089232a022aaafc06100be40947f1808eaabb06842c0817902c5556e2549498a5db015c976502d808240b2222c617088a1762aacc03f1fc1555e30d8b86aaab018c8b64a5f80ba297aaa9c6df09a55546059954f84e24f9a98fc8d3204e235443a826b263e24daaa6d1c711a9552e25584deaa93037401a5547a362134aaa2c4b70bc21342863c419218d550e23582232612413aaa0c007001a01daa9fc46d16b5461629b91cf230a1772a9ec069210154ee25c86cd09a554e62078567097a223a8d5c585015646aca90553788ca4cca90dc04724354d062c09340aa6b15ec0bd90d6aa67409c49b553188f63ea2a35c59b096e412ca35522b895e48aa968c4ad25a151ee0bb813928f554be9168122a783117c9e0552d8a6e156aa95c4c5013554a61359029126d4c2698488b8aa4f159c9674a8b881a2a2aa92c4612319548e232918ca8fb1b7c49353c780ba42f49e392d88a630404a3e88e30a61485e1a1866b242d) (q (ReplayFast.packedGroup 6 0x4e428a81b8827f011409f56f7897a5782b7ac22321591c0e02e8702ade7106c0e98034ade30b3407b56ef8cd215bc44753db8a724f6ab6dc4b92db55bb60c385acadd70cac18956e98a4a157ab44c4792dcd400625b900095171b7c5454fa38da63e8a38fc56d0e3d4f2603484532712085c9e442df85be03d2065c0cb2d121164b0a96e78082297ab72c4c32bc15b8e2ba90f8adc30d0c9c856df801e46e2b6ec1a901595a260658f151db65a2471b80cb1db6315478a51698076413c1119168ad130174b4453118cc24c42b6dc6610d655b662f0859ba45a23bc2cd56d78a4e0634ac256d58aa6073a99bc66b266d5b4eaf196b28b3715b427f816f0b355b4617080f4ad9f446426756cd8ada4cd2b65c9db11aa1b7c2674fdb8cca09547ed56c9a59e234ab63d1c711795b0e3a7874b0bb95a8e0549395059a0cac90e568d84b21e143475687881a180c97e56718686336a065c46701954a2e46389128197032c770928b2d6212e425a84b71dc63b6476f95e780d2579ab2eca0d03f54a2e0658ee11c5e4a2c76e86df251a3b7c2b384b7081a59c2945c0cb1c5e3b849458ee30d9a032c7708e2f251a3b7c25b84d325163b8c330928d1dbe36346c8840d11a65784760817b2d854a2e02e8d8d1b221c0e0a0928a89af179c26b41b9830a03ca065c1b9019631543815651827255f60c1957cac5f1e140b8859c8e073c7438180692d463c2a381c703097212d425b8f291e163c8caf3c5370352177422b86bd01591c0e01d840d0e0617842b3954511aa236c46988d711da217c45888811076527c91684f71d76579c9678f28abcf04e4022919d1d9e1bb411180770012579c0b5818320b205542ce8ef104ca0dbc15555e7ac5e03d41728ef08e073c8c0d480ad2bce3c2c29b85dd08ae1bb4a8386bd11b63ca448d94b2819706e462a87031e46032c0348f0b0dda12dcb4640cb8dda1c0c79184b709a62354458949f09ee217c469840d01963aec4598185027251047678ef12bc215c4b17866b1e5158be07a82e1008a03cc6e4962f050a0a0c989562f815e02b40c6834302ad4a8e33595e081971c0c79184b709a62354458949f11ae20ec46d888110be088c03c811b01a2032c95180ad04ca0aac15783db04a607240c38ef0a54706340ce90e91d9d1c0e0d491530a4e14dc78584b5274622fc46b84d328b61bbcb2e8f2883731c0c71e86e7081a06e471c92a31c5658bc0348e35096a594471d85672ce355349b256519c7238f420693411c5a15b40348e35096a506ab17c6e72c5e38ec25b96478ace5534aa2562f83524d040568e2d2c5e12e425a8e3f1c6a14dc22b86bd0bb958be2b6941baa9a134a9b2c4b726c94a8e916906711ae5514b3884d328b638ec2f384b51c7e06a47208e350f9a14dc2ee41b98e0638f437392a31166061409c80452882145471685ad01e603d401182eb037238ec25b85712836276e20691c6837306a42ba89db0bb607240dc95f3902641faae5c19d27854a8e3818e3d1c5600f4b1794189b33558491649a7aa360bb439b85ac828301040a095ca8e07269c3814a9183065602381c1432d8e1b9c946804114be11e438181ff15224a8c6dc8d991b82178412c87850c06133c98ed1190d1d4a8e02e8041010e08cc1158f652c8e02b2548c41d0dfe1c34388960f1b2a2a446da4a5d878e102a381c05d02860104043823304565b1c373928d083a29740c182e527da03d4169851b038e073c7b284010e0636e4af986030c2a34da52ec1432d8e107498e92a30e261bfc388960f1b0236d429286150c0613fc52e531d883a1c163a786f70e0a1d24292855ca54701740208087046608ac7b2928b015a07341f78288a3231d242b049a782865b1c373928d0082297c23c965103fe46440c292a30a2a269c05d80bf2d86150c3a4855ca32301740a18041010e08cc52f847923224c74000803d1b0a360475996c3251605ec75e8eab0ae24cca98ed68704b24c728c8d28d1b823ae47848dbd007a4a2c8c88f24ad0f01740a18041010e08cc52f84791dd236646ca96c32516061477996871d5d594602e81430082021c115928d083a024c0c39441038e073c0d381a3033a1004b6486032ca2179453d8d372c1e4054b618705018d59460208dd51ba65942b64c0411b8236f4b2856c7808237146e4805d0286021c11582331eca4a2c05681cd2d8b0f1c14456c3808201740a181c7010e5b060d381a32cb55afe21290690d195af601793eca06f13f427c9036ad770f2c3ef56a18a125a82a20c51528815ae629393a2ad6f159c8e356338cca095cb1956b584ca1b12a71c7930f3e538ab59c8af209d4dde36f9376ad6300eca5256af8a661c52b56c77306b15aae2d4854710315aa63118456ad4f12dca5256a5868605b488a56a3896a579ab50c0bf253d579eaf39506a4eb49d4a4b569f83a617e287fc66521fd5a761299038ad3714cc8fa423d847a0aba465c0690a6e115a281c4e31196140ab4cc6610d155a5e3e98776ad2b17ec210569384da094c156569181f25a3e01781fcad1b01449928090ad1715c4a505663897e4642b28d65b2cc5439637090e4827704ecb285689ac8e4162b43c03d2323186c30186cf0cc210947ec8659116e0a548c856478dc2591ab42c54b10395a0e2b693d6ad0322dc486868eacff4144979567d8c06) (ReplayFast.packedGroup 6 0x18a4bf98995131a18c44c3583b85a20b3430881fab05f0c0c17b82d1305d60e60d08168a1ab0b3c16687af030e0ec281cd03904da435415558378cbe4e32c0cc093303160d63f08818b06718a43635321a6420aa2c18c2531b2960be166823703e960b601c982b8dda088ca614b2b96562cd41b58b4ea9e31bb4a78582991aa51f2c13c3ff0f71609612e97e4b0470b44166861103f95f9611897e4b04312c4956581f8f9a207ac0ec40f238d606e2368d5aa3ab0b44169841723a9605e28a9816ab9b1604ae6581980ba5fca5f1cbe306d62f5ac0bc03f027a5bc2c0acb3b165e0d7c5a258138af65762940c4b125021ea434f4e7188ce39c29ebc00d27ad595e05e834f2cad60463a8855cb01f03148cd580d8bea189abe0c4b92d615c0e29a97c0a4530fcc9145683ad06234a96bd76f2e06000496b8904b017416ca64906f03f15f5ebeb88c0b0131844257921aa01b4034a5e57eb8bc25faac03d3cf11aa4d92902d2052a453ebe7d788b8af830314be049a7865e269a8abc04922ad60162c081b30bb1600e8f98e2ca6b312b428e804928b217ec305868710e64d62af5c7a309624d2eaf5934b0d395c262589708ad334d7488c9698b0031e8c34f552380a2548a9fcc91b27f15ffe2b6953780a212fca9b57fd80a25654902904eae931df4ba457fbabee38b2bfcc2572edd48e61ad83ae922b198425f86b31226245443a88bf24724bc2bfbd2832f215fd6021847f14bd5fce20a804321053dc67b89114ab630ff412f95b0a7ef010c23f9194a78f12049e348f990ce23e223ec04308fa4f1a8c6d3f7241e4632bf8c70b0f655fbe2c68420aaf3180cabc57ed9226245445888bf084a00048c657eb8ace4ec2bf4cebd1da257dc78f57e79b12361c18957e580825dfabf1c4b9096e3c92bf0c6e91e595f7e0ce9700afbb050c8d957db8e9e1572becc7bf0dae179469f57d792361ac2beac16902c605e41aa564d8da65932be9c64716b55c263d79708a9d71e6ca754e558e023952be8c377178d5f3e0c182e507555f3628680bf01e55a461729690af9730ec6968d270c7e30e2be4cad1158a1fd456b4a2f896228baaa3c843108a409c458883b11a6551c2125691808a5a42be3d06f206909360a78153001e123c12641b588ea16045208903036a4a9abe2d7bf24b556ee0c295baaf87060c72157c18a0a13d2bdfc22f04520c4abdec19f06965882b48c425084617ec27b9690a83f1454a0f57bb895215ec28a85aaaf7311d4a96579383065e4a88dd22d116a214427f95f70166063488d80d8af6f10942fd869eabe3061c1fe825f0f5e0eccaf881e92b2d4e3e25a938e8423084410a8312af6b1e8caf557b3857a5eb617d97acaf6322c40688422af5f120427057ad85f20a42afac0bd02ee059a742d5f51d0a179474447bb8f76058abd5c48709124492bd4c30f05215e9e2ba8a2eaf4b060c1fe81ceaf471e0487657a18f46207abcfc25f29055e7624f85b09ea312e47a8527b826a49eabcdc3c505853f8601f8fe0af3334744008cf0af2f02f4bcac17701e15e4e1fe8e42a6b74d449ad495792ae1092b97c5fb043a5cbabc8c7af09621a92bc7c265043a0af2bc6c6d7294d5e2e6228c4b0fea30b2bc4c1b521f15ad630b96b4af0f0c4cbbd82c32f0b0f2c361577b84f65deab78c2d32de15e0e0be9182af030d6c1d6577f859a0b440fa502d890240b2bbec18d25f55dee13f8312aef3059c0628714a2070114b3c802500ca440ab75c2cd2dd55dde02282e52e5e52f401781d320d603e2bbac5fb2bb949b6458926caee714e48fa57718f7a3fbc3f887f716f139ee73d8fdd08be3a0a73dc45b08d239ea33dc67b09495dbe33086030d923f62bb6c7090fb95ce60bb9738aed711d422955dd84b657729a9d5b504fa06a4b61933f00ce4d1c90e840326a55da6b6d891b11b654eabb3c6cb2b315d962f284ceaec70684520576184ee45521f1c9a907c55d7e8348426aebb131444756998efa5a62badc46b1d055d661e081faaeaf0ff484c57558e764b2aba9c06325095d460318454ae9f08c48919284ae9b5a04212574b84ca501a8eed1dd24595d2633086cb0d0d5d1e25485aeae8b19843648686ae871d2c36257418ace1662b14d6292a755af617296bcae7f496c0fb96ed072a059a00ec02f003a03e2b9ec77d17195cee25d940311ba027ab9cc0bd22d55af6b5e94bcae6f15d4a4e4fe1830a3f82b9ad36d0d855cce05e81b8ae630b84953424990ea0922b4cc6cb2d3156ee2bd94bf2b755cbe12d9408ab77061402280950af646bc05e95baae5b13dc8ce571187fa5c42b95c06320595ca63a4874b10415c9e411881f0eb21f3c95394e988a253a42295723ae46073ab92d2a712055c8e08481ca821b069426f81cd092a04342ec560584b65812b90c4bb29495c7e1bb8b08ae3b01148ce571b8cc21b343455719a49e05a2b8bc4f727434e84269571582724032b89c2fb052141ee09a907aae23096c162570fa6be0722b86c27f0f9e1b1204cc18d01315c2e24984de946f144c51b47438e861d1435857098af606042d757079cb213fc743562385ca588ab0dc7a72c355c161a194d0a83f0624a0f57038cc21b24826562182f658829dec4ff0ace4ef2b80c17903915bfe28a85acadfb072c1c9c3c5072622b2b7dc1850b595be605d85428373))) (q (ReplayFast.packedGroup 6 0xe0c633478b86f20df41ba8c708de31ce4292870f20d50fae9fd8944863f1e2c378878e840b1d1418f820507d5324e166832d062532461ea922687db204450843e987da0bbc1f44c1398260d9c1c0837f17b9304e6098bcb070a32ea609c36f06da2f52607c38106de32da606cc0d1922303c2e48c98981b324c60685bd1825324e2df85c1192562661b0837b06e632eac3ac4f70b31608e03496dca78312b49e04473808611cc031808c9a171ef468554e38962538ab7bc04930454e0e1909382a5af117496b515b8452456aafec40f2ded39d62338e74a903096ca4053efabf657f21f3c6df27dd0ede1db83e6a617103c9855007898e401ac0cc60930e94b8e05e92e286371ca418d57038b065c0a23ed81908f924d6c0c8934adc706acb7156ff830a5bfab25c05f2c95385e1638e169233130c48c52c1812a4b02949c2cb25251ade26186b6a94759e4a514f3f895e3cfa993c46d264d4cce25f9332a61b011498652e9893e4ba2c4bc66b25f2548a9fcd5230c364fe446057998eda129268fd7991a3d625627b9893809a48529f3c0b302de4f9ac48c87b055532ae1458caab11f011c09c851923395b26b649544b11b013413b9424b11712ec026933928b962262df8eeeb10f015c3e680fb8d861afc132861701f56216a27804d097654cc469588381524e5490e5881880e4952c3fc45908a15b6e36696da87b31f5c1f883d8aa5300040029528b0fb102440f5643ac86236ac3dc7cf103d61e621288ef0b3961de31d9564b0eb074c30f9848b0e71e8caff94e294270f0c1928203023a284a998c4d326624a5ac38c4bb2d6161be2388fa8a69312d42319348a0731b5481c586d8c3609b48c4586b94520a1ac34c6bf145244f2c33c45f24f1619631d85b2a267011c89952f5898e4bd2c31c845117e56528a6c46b2299618625a95e588be579291ec04324795fbe3018661081a2a8445888c72fde5d12c2fc4bb294a00049b9585d8efa1e1477a4b11807a446a20fc41f16213f4e09a818303893e2e7c58fd30dd63e1a7c5c6e10dba3e2ac2dc1a10315616653e9450a30f53748c39856a9371254a03949b28a1615e364861b0cc212fc359585591765142c29c4ff1591354e1e383d30399342e6858d5330a66152685c7ed0fea1f9c6855853900e1fc4c2958558fda1f9468358538ffa3552c28c2b706662972c27cab320bd4c861359321126d44ce23d9132a043064c8f9902125f544ce28c9132ad5701b4c0646b98d72085cc0656578b0a595aa71c7a30b5d4ef60b993bca3430a048d053c384e20ab291fc415002e008491f53c18a3e5e9a9c0c6610d9e58d2980c1a1278535062ba91f50f9a14cca7196aa9a1b420400b92d0911306cc2ed48698afa15fc24f87cd26de1a8435f879d260117de3d2936e85b3084c2fb862882eb0b640ba886911110c6e18d80d305b53196308938097b7301460087ef17e12f5e63293c117ae2f2c1b08bcc97af0dcc1b38bd6979f2f6c5e74cfbb09e343467d87f51a8134363f9880b1a19613e40388050fda33fac26c04505ca07f2c25ceed1d5e05bc7615771aee22df25edc36706fe2f6ac24c6730bf14f362a893ccb08f102477a532580a212d423493252a0d611620a84ad26d5610e82c83d3014d60e625887a326dd04462788111018d54ae026952aa24b2bfc579829f15dd21e643388792249604e42f88752f56231a9b0d3612ac95ed627b8f54ae5711ccb955795920a001482893a4a4db01a42294d57830a04e46ab50d590be0542817c03f059a0b4c09a9794931b185cb0e42c7858e26346ce5029859a0b4c50d4ded85a606e26abc51501e90b1e6e28d57058d37ae2c082cf05a660e26f1d5470139355e16882cd304a09746ad84690076355c6e686d326d2563446a88d70bf622c441d81f703fa527c10e804500f236040698b309aaf0b34c128d5b007611a412e81131af212ec6ab8dd30dd25314269821d11aa49b40fb4d5784ba044c6bc84bb304a356c026846900760b34aa3809d04ca0b4420482bd043a01dc41c88b1293e109427b85fb2f6a07f46da8045245a3602163c2c70dda36324bec7af2dd90b1e1638dc512fa0c0c17b82371aae375e16882cd008a07ea6abc30305ee08dc16882cf059a01140fa82610d2e2cc459e8b8d06d636524bec2c71b8a26344be846706060bdc11b86ff0e26356c6c68d810446530ca628da51af201a482c82651aae0944c1890d51b6a149427f8c3e9ac7098486a4d57855621f443f888110ea20ec46d807709a6002c81449cf88d2516c46e91b692fb00ec01e8d62858f0104163494f82f6604a1a2c67109624daa163c9cf00e21c4418182c70e260c1416782cd3086355c6eb809300ba583c946846723aa4eb44b985431bda25b4446897d0c5237ac6f18345130202144c7852b129e187418d902eb08710341678d7901260174b07928d0dda47549d689731b7a22346d28d8720b212dc2b8821d2baa099446a88db118e220411f82aa939f273c6c694f11b49273e233809706020c148ea809508f24bbc0dd942f139d610690980cab07f0b3c16683fd04b60eaa4c6c98d1b8960ee59d8b2f06d62dea4c6c049131a608e18182f7304660ec12e8236931b01244c6583d966e2cb41af8b4295fb18dc3288afcafe70a4415d498d8e220c0c308922b1f5260ec91780810aa2) (q (ReplayFast.packedGroup 6 0x269c39d85931a920594483939b092a3d8c26d854d15c23c6a7b1cf1b1e423bec7888ae10bca1534a214c3584c61724776459382d630d42c94c078bca62ca5b8ced502e23b02575c4950bb52b866038b7115d616f45704d4da27e3bba6a5cef51dde17947754b718b7e17045b84d25865e3494b7549c7814e0a1a10ac3c7042a5baa06ec32f01ba271a602c06d2d512fce5f987f90fca30126a4c16b134e222a6a3d25b02c135160e881f89a5304e4445c88b30952fae7888f1f1e363c8478e86e32b312f66589836d16752f0624b979c86df2f045ec836f17d517262e48b4106da2c6a2e4c38506e22c2a094c5c9025130260f78434980f2df45b485c915c52ffe3a4874b10312fd65fa8fa71de12fd63c0877f1f912fce6018c070fda30225edcbdb17e61ffc3f38bf497e7301c4028bf2935726ac20483c08c83347431d8c328c7b1904be58c3b0c7a19546294bfda34e189a5bfcb7f17fa2ed431b8bb697fb19445fe4b7f9772300431d8bfe964b11444e94afd8e960f2cb7549ab95fa2dfc15f89ab03de508c5924ce7882e18a257ecb2516fe34a457e86512cc92bf657e8afe964b2dfc5928d2919ce3142694c3c70e9a085cb754ce7964a2dfc19782cd19ce2c045c58b898c762e22673c74d2ef6415a320d7cb187635343208c56964b2eb459f8d2919ce2c6411d8b2499cf2dfc4d5832f059a076c0f7825d130e2a3c5fd93df18a235243a68ce7189a03a422586290c5619dcbc34ce793562eb46738a0d1a960dc477886dd308d34a64d58e4d0e762e0a5bfc1e913560cbc16683f120362dfa4d5c32f135608a41f88c931a4b1bdc691c13905d90b5e16b98a71a52190c6934d218bf6460c80849b99dfe095c77349ab935617ec5d683f10382070c4dc8493092a05946918d209117222c75581711d6d222e0b6888a9a470cbc0ed81ed18a21d34b758219189a271c01a4d2183820fc42fd832f059a448c0538c51057e1d3410b977b05212ea63f28c4a938f0bb437e80c6937317ec62883f10e9a5bac10b82bf04ba07b4128821903824f7c22c951b286e070c20489ab065e137c09c8d2105da28344d386fd0df21bec3ed8625234e111c06393bf138e26e45d48d231fa2400c7ff98cd1ec5348e5ed86d10dd23fca4e3cef51de23bac77786030dba17947d38d3c937326e44e38f1d0c063bea4e3c1731d7a3ad4b4c8eba93733afc7908f2b319a3c0a4d5c5fb2a360cbc0108019093212844e389ab286e4f7c628874d02720bb450686f90b620fc420484df13725bac69087db00aa3c82690c623111a120a4d5c9c30c9626aa31ccd210c7235143278d468c7318f431c8d489a43349469086371a45629e32286491a99628e5ff8635177131361098c4ca307192c32189e4a023279c54f8647151d3146c5390111a9231446a34c4f8b2e165452d4c4d843203a261bc7851b2d30d62cb859516c52fbe5f78c35186e314c3198c38986f18d43268d26986b2fbc6278d230c8235125f7cbef186a18ec3298d20986b2fbc61a863918992fbe31786470c8a30da5f6c6a30c292eb60e081c331a60f145d6918320e52eb624d98a297570f141aa4ba997522eac5f685c917e92eae2e085bf17dd2ea65d58ba90b7a2eb2c6bc067014d635603382790159634e19783c505da1be41aa58d18b262b2c2c88ac88b272b545b3859316f5633e77f82591dcd63363c2817309fe2faac29cf1d1d763bfc0b99852b1973b7c12c8f22aa931534229854281d303a4aa44209841a0822c64d49d106d631e2308927241e5142c62c14308fe023a8b6c063028645b2c61c679094963063be90ecb1471254c5158bf8f465bfac5ec45f2e6d4f4e813888f013615949e9506b80ae1184a9286d320d562ee02b845d24ad62e62609451310e149c24f91f4b16f01dca4b863b012162d631d903aa7f31b449fc40fb80ae130407d58b389764c7c9ea58b184ee0bd2c57c4bb115e419c81388bb11ae603697d94510b7e13428c6c6d32319365e6cb8ee69f4b224499a888f121a22bc34385910841365e7758fa51b2e364c3018ee9096a103c36f867d09a6529446a88d3000200ec01e88b1204e22ec7188eaf084210fc2209841046213dc30c8e991fc24bec7768665238e04142b593cf206d3e9623084671f491c6e569980d159a1c6c3a94209841200d2c06cad315a260343288abcb01b2b4c0f4951315811db63b687d8a47f4204238923f00da60348e754718a3251c29edc40d259d411e04990469fc705bc58842358f4616b2116c143238608d411693db03560694ad291911fc54f6e8e181432d86073486d83f101124f6c7f158ad8fa20f4c2ed534d892e4d32c55c277230d62a638787090b0d314631d8c50b14f629cc548c4f0c62314ac54c64b0c7e3512c53c6510c6e190c62658a58ca22cf2bcdd073079a5e6ac51d07306aa02f42c292c0b143159c262804d2391627e02695438076550ac36c66b30d9627643c890eb0db1b54c36589b91765ae2c22d2fb11ba4e3abd3c5152f4d5d8e0d281ab2cb5500e338926aa4d349a446a53fba61623529a4c3c10ac54bde6ab8515030a597cbe6854325ed489e1e4840aa0d7483ca014cbb8b025d8a47cd1f311f2561265bc0512691320e885984498e3127c93c4c678286071a3c7c513257d0a1614280ac8f171e2c3c7838506fe33023c7c78b1906) (ReplayFast.packedGroup 6 0x2ba41f58ac884030d245bc8af916762b8c5b48741064e1f941f582cb077e1d840828b7d128a2bf4100889886931fec59f8b6d06e22b24573432f8f120bbe1778ad48297020c09c81e900fa10040e080eb136a0e6c1c6839d06ba154c379814b15a6195455e414b82962cec59f8b4116722b7421b85950b7e18e47bc939b1ffd052e0a58ad90caa2b9a0a5c14b077e0cbc1a494ca865f2bdc32a8b6c81d7050c4da80830e7601f41cd838d073a0d7419785ad01d6077c0f985530a9207041f784012c4225044d38597160a23da4d3d6210b5a144416689a72e8e2aec95387210de72cdc5a98b5515be1bcc5634ac9877e0d224d3d6210aea44f44d381e92dd6086431e48f78b5e126495e478991362b2455e8ad520222b4c561878911ee351a327c64f17722f9c3298c008c9f2eb45d8864f176d2eb632a865117c92d9e12a8c6296c7095476b4b159e46095476f4b058832105424985af0a492b6e3bb90c695771d2c4d34a178fca2c1244bc3cb0fb91a1602b9594883f1dbc82141e79d8a3bec0b78eb08107107c2aa807d07fa107c041807d07320e6c1c6839d06ba079c2a9854903821004342486b9dca1df47704349820a16fc1a446858d0a285c5bd8b4115d22dbc379c5bf02960efc0828349833221b443588e7112e14b43798348942f16545b994f516a91a165668abf15aa2b4c56586850ff63caa4d5c0411355079e03e839903ce020c1ce83db02363c7476e8a1716362c5458c868315b60874158887f1076192455d8079010a38e256dc39916322c543258aec942f079c04182551e3928563fd8b12938b0f049ef47219cea501220fc07d07360e7444d841e885f05bc760441f80fa0ff44e281e7083e095476e441f80fa070439081e707320e6c1c6841f1df610d4217801b092a2c2c55f8adb02ce052c765441f961e107c58a49c583ce020c03e839b073a270e44d8f1c937b0f241e39002936b01f420083c08e43155c39049ad897659d2390c07d07fa15340f3807d07360e7444d872115fa07041f785dd15c23884b75472180fa0e741cd889b135a079c04181430e4211ec23a8e391e3a3c1c8b48efa8e430cbc03e839b0732020c0f3854d073a226c18381c1080204e40a1838d059a1c844de85dd0bb21dbc4da87da937b3c6c5709385136b3014a1b84828e430c1c44d8495092e05942ec87212036082c360938517d526b622c81e7010601f41cd839d023610040a181391dca26b444d8f9d1cce3d5c7ca80390dc626d47c180cb1e7226de25d9330936b3e747ca8ee50dc611c47c794c326c218d45c049af81963e1a4d6c45907360e7423d847511363e747338f571f063e3c01c904f00a23eba49fc4a329a9165e250849b006908262bd8577018d079e03e839b071a0e7419782cd0b5a03ac28285550aa615240e083ef0802588406393df03ae079c80d893f061e165c10485f92c2124fe57e96eb0bba24fa4d5c22b1a89269eb61893e9283044406384ed0ab124fe3a4874f15c2379c712892d87d60dc244ac30f22b11c8639088951137164cc6848959cba3de47b4822316062c043fd8af88e430dc41f594610c733c840b78ebe87d70fac21b814b15961fec56a443796821fec59d43eb95c61fec574437195a62cfc0a58ae685df2b2c3fd8ad2841b12bc21b408380fa0e741cc869e80fb546c5d689ab0382070c041913f027207a40f082ef31a22eb44d5807d0382070c041913f027207a40f081e705de546c2d6820d01ba0fac2cb8209086e1a941b842098932124c10445978946127410443eb935a26bc10443719fa23b7412c9852841b2eb4197807d0382070c041813904560bb439886fd2a36083c106830f059a05949cd89072a92156422b912f09050bbea8d85ad1a92164c0b295c11869020e89f832f0c72020c5d68b3f175a2bc45d698a481070fac19789ab00fa0c1c041840b0fc6070444d85970e420dc43b089a7127e24e4496889506920bbc0e08ae686930efc1a442ef9a8e50fc177894502962b6244dcb0302720cbc176873b170a192c5c843ebaa362d9c0e1951b0b5a2d8c041832f135601f4183840b0fc6070c0e08bad2a3616541f58c1719c20efc0a583710ec225147b6889b2a4225041768717134d0fae0418595065e26ac03e830708161f8c0e08bad2a361c641f583270c9618fc4da89a72a2e24fa4dad51b065e285c50a8cdd19be1cec62682ec934f0dc43c443eb981630a41df814b06e21d841f5878881070cbc04186398e62348a041d5c70386518a03ec2cd1a4a0c2c03e908d078101f64d3863901ba070c4d58bb5080a020c03e808503d2075c4da89b70c9227144e18034936f26f44c38034936b26d44db8034976b070c4d395c728c52ece5d998a317f52ece5fb8bb30c622ed25fbc63f0c962fda89fc13914194046564871d15a5400e02e80ac9fa33b5412a8ef09a8f0c9ca1f46399a4a0f245d68639093e351a31ccd2507922eb431c84951a8f070c0b24ad79de2094c7704abb961e2c643248b148c73070c69283c9134e2bf431c8acb1576170456b4639975a34941e48165065e5484176873b141a4e6c4d389ab1dde18e46a393fd04c518e60f086a531962afa16bc2d70c71318e3678c629f93126425085aa9f4f472400591b89ec71784c5949a782d634941e4830b15fa2eb4a8d832f059a0fd409c82ed141a))))) (q (q (q (ReplayFast.packedGroup 6 0x29821e7c10105e10d5e0ac83cf06ad582e19982b90815572e28885acab834a9c22b55998e5e2feaac0c029003203c295cd2b901593ce679c86f917f52ece4458bb2aadb0cac1cc840aaad304ac03e4175819e1c8c1c18174aac31afc10b86c2a55f12bc9574d1b9a3a30cc31d8d1a9a5f33d4697836519b5552623f8e9aaa371f348fa854b1041545e2578430aa0b0b64314841b006953d618997bf20f2084c0fa54eb82fe5eeaa72c7a309620974af586a32bfe183c941850512453f4612b8fd0a9ab0dac5dd54cba996062a4e5c55b139615828c8c74f2321532e0cf965aa98f19c425893f3218e21cc82354bba96a02fc50d546b8f4a0b9413094ba93af082c4eb546584c21a7aa30c2612fed510e2bc93990b6150fe0d481c8a8470b9400e9158a82334ec69e87fd19f1501628896eca72311e430f94cca70b2dec5bc87fd16894d5e200981ea68702a498f5331a04e1984447800d207d4c7e90e93472b014bfe30d97d72a454a56b0896130a0a53aa92fc8732c3d113e3a7874d089d494e37382c6a48f5c5cb7651f186720cec2b051e18d221a5425251abade221cc25897cd24a616c28c6d2ff2805460e195833303f544ee89d86a2a2b30984c26513f8f221e74863513b8f321eac8635119a48e22ba872c5670efa4a52428c73705d9036e059856d09fe48b445788b52046214482580daa1ab1a8c35087790bf661e2848c8d511a6231c81385bb01354106ae5819d004602b2808d81924be1c52545c46715153ffe47688c726ae16727d7c5672eb93e962068fa49f3b00ec028987700ed38962f0856728d531c64578c711c493e3ebdf82c29ef311848c64f6da49a06740bb91aa9ed306347abd2fb11ba51f279cc8150fb5034e5e880d3173139d69f2944885cf01248cd82e69ccf088ca634e5da892064c2b880b321aa210a712c45b293a22ba42ed18f10ba465a710c4f108ad379e2be84a49bc713bca5a4ddb80d2185cbb54d9584462bba6c3cad1054a2b126a4c4ab2081349601d8d249a8f09ac8724d25a38a4fc2691c4c129cd338617c828e99bf01b4311845299bb447c26749158c3609b448a4c9b8dda12ec98f84d298ff17ec1f54c77809a4fc4420903e98db159c8f0877d0bc64d0c4854c638cca095c89d4c4d88d200ec6f14c35a2e629f4a914c298bce519260bc0c12f89302e36f9561209d238e82c8065057e5834bdf471d90224db2094c71d0252238c3a948a9901222a25fdc33714452fde1e5913c91530c8c454943e97d701145d84be787a647c24ebc3d32ca50c6e391837705910bc618d89d705e12f962bf85d697730e9c4d141278202049a5dac813073a102a5d8c7312a092eb60ac8352822f045ca084397821601f21abc39706ad2dbe3b68a110d452db6236936896d312e436b956c96a7094c9c84b41a41e10f259cc4bb09723a9a588c409303d2bf6346847b1b392bde2b3953695d32ef4871818a95cf117ca4b4ae38cd612fc468468d8d1a10dc346954b1b892b7e41b93f095b3190c5ae4a158376071a346c68d0cfa2b2423d8d8d0e221bfc181830105ee0c146ad861508d6180cb0580451b0228541fe983f02d6061c0bc8db516225f9a50acd95142a0b3c1668c77193631b436e835f1ba6102463f468d84a22b645648d8d1ab6413c30188b7121a438c6da86650d1a1e1412d8d9495bb198426388d095b336b45648d8d1ab600ec234866515b228545454ad9881a0c0c18082f7060a0b3c166825b307e0ff40b58187030605e41d68db51b025f9c3bc848523b92b2623d8d8d304a08c4020966095271254219493f8f9a43c233dc551104511ee6c682d185a236b423d82d109c236b2168c2d11b4a5cac6ad82d11b4a0b1c33d86df212119ee038981a85a3012421c82c7082a1c44181830105ee0b4418282cf05a618a436f867b1af22b24841893f012a2a4c50e97e70c360d0c6e68d950d82096c13297e507ce356a564c43906060c141a4806e8cf71054049908300961184163871108720c0c31484b5081e105418082f7060a0b341698665159236d42569429129e3604bf380b30cf64ccc4688dcd10ce4cbc14091751b7a1b040c6849f21d205ac86b467b81260b1c33e87110e1a15942b88dbd265e19ea564cac90ace15b46de8deb1b0d2b26163866508c21b7c25a840f26664cd46e685e1265e36f21dfc30305ee0efa55dc6e31dc92a9e33e8436942b095c6ca49c38352430a4dac47124d9269e20784bf312d251602b95249283062c0e3492d897e103c2b69896921f11d493648f78a9210c244cc271098e5392441c46929891d0e25c8661120a233c3a1890f1106409c1389007207e027c15694ed077a4f5c2e380530ec61f123c4c2cd05a655a23a0d033154e24da39dc26b07cd1bce13590332c4a0aaa32ac40f2c9e51f221bc2c71b590fae819911928f90efe11b966086e3088c6ad434984626312197c4bb29c90c9e2b89334859709ac6ed420196660d7c5a0414b878603fc44240eb88d226da041cb7916f61f945be407d80fa070407589b50106052c3a7854908020e6c1c6839d040224b41ce8399071a0e6c1fe840104020b2c44d82cd1dba3b2c0b08165018a161412a94b513850b2e58d8a151631080644d8f208297020c0f4807d0802070407589b507360e341ce835d0296226c1978f2104022dec5c88b6f1682) (q (ReplayFast.packedGroup 6 0x8fe1f280410c2219f41638b25186239ac11f82c9006e17ec6158e33084a419c46b95451c7530ae33e83e5058e2c94618823f059207cc02280370c221a5434b846d18563bf47588ef70ace178425b9545081e32dc66288d5019e3ffa42ec74d10b930c600c86910d2a51a49fa8c3c985711b433e82c7006e17ec21288af1172419c45d883f11ae5514613823f1b8230f47844c2788da30aa11fc23f0d22345c35f4b2587ca0b2401b80170c2217ec592846d184e3c0421288af1172419c45d883f11ae551479289031e1a30ae7ce8090984f11b436993632b1a34742f08efd12063bda592c3e5008200dc30885fb1c7e563471942c987ca0e8c11f81f3008207ac01b80170c12184434b87330bf62c946158903059239bcac68e86859311b4164939f08da3ff43948c390446564c7e38f831b020af42048fcc8e531b4c78f42c98c7a115468d960d0a8e0b2461887291992309c31d8cc6985717ec73594c9185630fc7ef958d1f6d30fe61f861b1e3d30fe69395650da622f49818fca985739dcb268e86964b19f41f282c716490f9611f869118561afc61583e50746010401b86110d2a17ec30b874d09b238447de8e7d1a2e11ac2128fe9115e22ec61e8fd5097a525a61ec0190d221a5461f94690ed252d2615c3e50746010400f80370032005c30886910d2a17ec615949912063ef473e8fed1fd2103423584250986419c33592c5119130ae2fd8c2b09b23ef2615c4d91cfa3fb47ea872118790f9602286110d2a0f9461583e518821a5426c8045008200dc2fd8e5108d610944578c8527b63d7a642c0451bc22c9611f801f0032005c3488695094a558435f8de31649310611f8045008200dc00b86110d221a542fd8c2b09b237847288f5d08d610944818d17115e3d6c45d95230d7e3d7a61ed205084930ae26c8f5887cb0e8c022801f0032184434886950e660f9429284eb094930769dd91968b47316c2de8c4087cb13842d142c987ca33246448c391a6233d418c82a10fee0b221f2cc1d0c76321c6638d2b19e60a8c18c83e4983b30746138c2b2cf630f418b83e590160b261b983bd07ca0b22618cd13186218ec68a45a3847e07cc02081eb0d2e374c27f9615154e30c468a8d111a32168c31d87f31a2633bc41787a5102e32147754cef8e9233bca5a87911e31374e3088ef899df005c661c53508a132166428cc306e633ba68bc74d003e00643488695094a4e642be94b4991f15fca5a45a3986234543288d1687471a541d181eb191e18f426c874d0d2219f42d184372495168e00f80190b45307e57a8c1f16b536062f28d738dd234726b4d4b51acf28dc94f4c8f87461e5c3d1804103d61824308874914ae0bdc17d833d296a28dc2ad85350c5213846474ca39f1209ac7a14c8f8e4231ce5ac8af50c762d6a60fc65116b921763a4863c87471ccc34b86950d22184400c801f00820e8c00b8609094a137c6f188732bda120a242c48516261fcc4028ca2890b327465087ef19290fb62a584f487572c5c576829d160d0e8e3d187af059e0bdc180894f15fa0a4c60f9831081635a46b98d6707c231ca11fc6110d221a5c399823f050b01041428d6b183e2bf2142c0410d1a307c6ad423f87da11643b2874b03e601140f5801f006e006400b86090c221a4434a86970e6617eca5a96991b0212942b28de30b0613ac11f913d17ee21cc4d283d707aa0a143da83ab02d607ac34b82bd08b2121402086111e0638cc1d18ed6890b0114020801f006e006434886950d2e17ec2428425115e22d4813904b24fe13fc7158e931d725124755448580823c8471c8edd07471bac1d1423f8ef21e943d188130316405c5eb8eef1dce222c2068eed1d863abc24290d510ba477438f84ff047e16fc6474d818eca1d2c022801b1ba628449af87e1244a1e943d197192ca6062c4458b7e87db1a5433e84d9086e1a546c087650e9607ac30486910e660fb4a5a4d818c121a4434a87330cfa36043eb87cd09ba10dcb544d818d221a540f586090e66360431e8dd39022295c17c907e9b031d2c00f80190e0e374a1f6c7651b020fb450887e12ca618f26c0c045003e006461f8d810f4a1e8c40884a50b06062cb75c88b0c9d3606b54830705f218a452b863c98af0c1c3148a28987f006400b845109de4ab21d1c7990d221a5c0f58223184207cc30486110d2a1ccc60f8c57074630bc14b8c3f184a0f54b544c57803e00646c08c2f17f6315cb758c5b07965aa6b54936cadd71fbc62256a9803e0064b4cc74b1ba7107c2524d8198420f6c14b83ab184a0f3461f87db0d764db42be9086987f0f6c62d87f72f15307e03882930e260bdc18182372efe01146c08d9d0446307cc18937d0f4a14946da8dd309fe1bac61f4c1f9b3a36043898c210daa1bac6e68dd3307214946da84ff183d59ee61c8c1d054a30aa6f1c74f0ed2378a8c6d18d095e10ca2fac6290c5617d43eb86c2accb0ea49bc566184ba1852b29c3070f9e189ab27c27f21e55896262856723914ec601c84ff08d64ec28c5c4bf2315275e19c89d6885f10bc76e53798b4a47ea4fbc3db054e44923a1c6cf0e865c6a3a9c76b0f711c66396861485e71c649bc875305e627dab0fc09500be59ea444c5811111584e1e483c701550eee07f83bb1109583640b8bfaa9570c64a55431f863e20cc1644a618d2e) (ReplayFast.packedGroup 6 0x298eb94972694b701a4a594a478982621a513c4c3242d21a624a8868941f019c8814a0980923cfa4f9c49725d127b6258987293cf253cadd49dd89865bba4e0c139152126ee39c951c8d0760948bc40a5929e029215cc41b082e29a206ac0d513da25da06aca9b14b6126c20c841701aa0c2418083cb07920f1453183ef150e289c4ee85db0e62150c5078a7306d6622206aca9b13e60ae454d83370816126c249839f2ada16bc5238a89066e0acc7378bfb13ce1cb406a87ff138228245468c4f0c063d8206aca7b1376035453a8c4f0d063d8215cce6f14b62a941f88a9b05723ce2417c1a52a3d0ae654d8417093a2a7c15a86c1105e00cc15c801f2eb12a9655587ff150d2a7e54d89f3878227ca54dce6f132e1fec019801f004e00c4a7f4a83878a0cac1c6840a94c7127424d830b078a2b6a52dce6f14b61f9c3f48a7a94b72a943f98a829407105420c873d0a49035650180d514b5282653180d514112a5e7588ee702da3b1254ac665238243fa38cc41b082a1c624f9c033003e27cc0fe4a8f9016202454f4a8989361cbc5824a7f96c63bfa523ce6f003e00c407880f90aaa29fa521c49d147f0f1cbc24a3b878e0a1a159ce6f056610544c9970b0dba1ba47e04a3587ae41fa510cca304ee09b47994a1f858e37da4fec2fb20c50ace73789930dd610541598ed693f71d2c3b290c693df28b44cb49ed9cde00cc00f80270062266c40194fe86370c5c18d49e584ba1a924f0c557010d0ace14982b315fa105c20d8625093a124c4f686a10d3a27bc4f08a8d0c6218d454f8a2d13c9278631789e10c6e28b454749ef893a124c14982b315fa27b4350869d0836105c3128a95151227843218a2d152d27b624e84931cde0acc4f786a313f628d420c94b51eb227b24fdc4170836189420a8df51c02186c3688a9493db39bc15989ef13da00cc00f8c3093e753dc0fa49ed893a124c73782b313de1a8c3b58417083618944f989ed148e287c4fd8637156127ee3f689fb14420adc11d89fc943f2a5c3f68a9a93f71fb47ce49ed9cde0acc4f789f3093a124c351876b082e106c3128a9f152a2aac50f87f1147608ec4fd82b713d927be20b841b0c4a1054b3086970e5a290c15c89e1153e2a544f6c63f13c90ace15983c113ce0cec12e95b293cf12742498a5714461cb434e42b3893a4fcc51a8493082a348430b86c122a21afc82a89ed0c7618dc3178a8f13ce28841598a6726de27bc7dd8a3e93db348430b8a35093a1afc82a91510d824fcc2498415153e287c318863f151a27941598a6726de27b451d8fbb9eb20d846f84d21882e28d41498afd093a4fcc6908fbb1eb230aa7ddc493248934867378a3505262bf47dd849d27e6124c20d8417152a29a43148d212ac22a34a198f59893a124c20d802d22922ab63b28a00946b39bc24e8415155a28d49f98e00946b105420b8df50e961d243a6861b152e2a6c3f883fd14692ab61498afd1eb1290e5218aa5153e1ff451d4a7f955a29fc54187f914f52ab67e58aa5100a2ab27e5c7ff0ff62a7a7e3c4f71f7b04e407b49f393e627b43f689ee948f291c3fa88071561291e52387ed147d290e7de8a430ff228fa7dec80710022ab27ddc9970ff2266a7c1c4b52bca5752126c3430499278e534898e93c3106c20a89e113c6191c3288a891f062a5a7dbca7d21dd278620d84150c6e18ec31789e71f0627827cec63b13cd3e0e39696608c5b083c3164f5f86be3bd273dc651132d39de3a6830b061e1d2c84f4e6fae1610547378fc51cf6580c73b8ee51eb7007c01392109cdf39dc772970b003e009c9088e6e9eb31274249825f227539eeb858415082e3d6473d8fbb08c639ca7acc01f004e481a7a1c415082e1c84b014e77ae163c6437689929cdf105420b8e7b2c0531de1118c7681b705b406d4e6b8272588a6f1c83b224d036e01e80da9ba71ccc30a4d81812615fcc6141ed83b607b401a4d2ba5de3c1a68dcec91d6a05bc7884d1997a62f443fc8bd497c72f8c1af837717b9345e5dd97d1177d3456256851128bd344e04a857b3041344637e97f099e717a442dc85b024133be0bc81a1273533263e38776990f0b249504c3f808a0b941308183201930c6a7b86a6979f04e428a8185235522d601d846928ed1a463ea931887474c1484242c985a60314a5a42858336589a01bc01f00321a4434a8037094908fea918f08806f17ec39986970d2218441d1823f08b20a1416487910f4a07cc0228041003e00dc00c801700361a542b28de309be120c61f84570e9a52d46438c31031641d45e78425115e22d4811904b19923adc765911506863bb2664d0d524fe13fc75a85e11d712f3e77c8efd1df63b9c2f08bcf1785331e78d8f1f2b3e3c1a642c5670bc6524a164c2c90d2a137a164c61105923c0c3088ef9187e1ba46424cc5896e5d92642c7790d2e1a54308804503e60e8c11f84591909321e3b495c4990b3ac477e8efb096e159c2f29365199629e446a88ed1ffe03542cc42c9987e08fc22c83a3008a00dc3bc85fb084a419c46b82c9190a3c4c7888eb50ace178c27f9492990b30a478d8c41896e5742164cf271e323afc1648f20987f1844020823f154e120c00b85371a2e115a61ec6e91dc930c60b5888b0b064a6a615d56113a61afa592c10505e10f963748b5a859313fc2b385e12925))) (q (ReplayFast.packedGroup 6 0x26c53e93a293df1d34ba1499d82da39724cbc463084a49e445749938b7e4e8a4c7c8532a5d262e3d395ca930b234c46b88bb107662d4ab249818796204c9b6497f80a2409c45d94252d6a55924bbc8af1172419c45d883f11ae309a4b9c7cd185525b625184971a8121b60cc856910da239c29649658cca095c344495f8aea47d24acc3e105612556308869e89af1b8c26b49338f0a1a2c86496ce92531bf42c349278dda30a41f090b6923f456438c94bc91fb1e4491a48a98016095481c48a58dbe20ce269881791aa1f0e5508c628b6305ec2d8473d83f207dc0e9873d0e291e1e0bb95208ebb19ac1368753a5164552396c3d50d7a41fa38cc20f13a51ab639e89d88c5b02542c2910c8b4b13bc27892ad17f9126e39c912889273e140658f3a870754848d7858517550dfe1c1837f16350da61b5836915a9084e00f8213043200d2220c01f07aa084220dc01f227a5e643ee43bb86420eec48f431b896a0c6c4934419acd22e0220bc72d0a2e52ba20ad3df13a618f21d2c3a5176103561bb80d487c714a496443bd88c60a321bac5e130890d5e25a938f0637483c2204127a116049a075c03b01d50b3eaa282b9a7b6234a159c20b0d810a5e17f830b081504a614386c0822b045422d84691cf104561598fd681ab1c8c18d88330f0d00ce75d82551d5900c62008822805b0a5c1f19008804f1cdc38a401f805a25dc15c80d50066007c013803129fe1ab473787a3057203541ba85a512fe106c20c8e6f0f3e1e4c1de896d062e04541af8973059e0d5c843871512b226743a78749130204a44cb411581aa0ae43c9879f0f4e105408a43758572035424d8493082a25542d58735102e39bc3d387930f460ef44b68375022b04546f88ef10d1a5c2c4c986e71dd50ef606a82b90f261e7c3d3841b08320b3438a82ff10a20ef428a83e98e925f6a1dec49b09264dfc49443238eca1cac91042b9805a035420d841905720a4c4bb83230e921cac40b8e6f10225c2c4c9899d15fa0ef438a913f21461d743b58973082e25b465182c507d207bc4c543e99326191c4af4323806600c400f802729fe00b44bb829301aa265c4048e6f064625b4166873713f62082191c02d12ee265c191880901aa544c499899f202623f44ac897306ae25541ba83e8882f0d7c47e8eeb1de2229436687c2857300b44bb802d102e39bcb94970b0572035420b83a90c5a3b5477589930dce3bc4163913e8c5b035415c8417005a205c73797290c5a1c6489f80d5075225cc4c9876b0ea62984395898b0c86265a38cc2cf12e518b64c9841706be25b40f081ef12be191c4c54417805a205c737972901aa106c20a84190c5a29ec851913f0e321cdc3a984168e3318b401688171cde5ca406a841514f644fc019801f11521c640fe48a98c5a00b473780d5082a29ec019801f104229bc4fd48178d5a2612316c965054a264a20bced512ca0d844b942b9805a073c20b80d509361054019801f004e00c44aa94ff0d5a39bc3d282b914f657644c9970b1c2e40a43738d1a857300cc018801f004e53fc31686ad1cde00b44bb835d01aa106c20c90a313f61d244ce8997077a22a44bf813914060ae2356c02d12ee202c4c9462d805a25dc06a87a10e562a3c737441781aa126c018929b082d04560198031003e009ca7f80d50936106c20c89fb0e2a267485781151ddd12760658ef8882f34a44aa42b9882a007c20c803114361492159c45f1cfd00b601680d5083600cc00f8419004e00c415c8e6f082e1d2c3b283cb29fe264c15988050e2a1cac4cb42b38566035417b868d05260a8c20583a112c9105e4ce82b9130a39bc06a87ef1512265a15cc02d01aa205c73d8992822b04545f6402d81aa257c0168a870c5a26744c78993082e205c15c441781aa39bc3f689ee805b257c0168a4301aa127420d8027082e204c9b6933f14ce1ab2618cf8d0c363e6208ac5b50b7a04544c049e381963b5a06ac99301aa278c4cb40d581aa19444af4bed8b822562016c49d003e00b40138031082e5584a8286be93c730c406ac41b082e03545f68993132e18dc4f1499b8e921d2c40d40d581aa082c4c5899b132618bc4c7499b8836339a2c8c0cb1f81035624e80d50d8618b44c9898f0c5e262c5f682b98c6e265a06ac99b01aa0ae440a859092d309b413b8f368b23264c4cb8591093a106c20b86ac8b231644316c41b082e18b2356ca690d81164631b898e8573313c20a896912ee264c14f8a7b133603543a5841b083237a43e687c90e2a25dc4c9829f01aa313c24d84930066007c0138031104653fc15c872f131e16a44bf86ad0b223e7a6f4c96912ee264c14f80d5004e313c24e849b092600cc00f80312e1653fc15c86c1131e489435689731f323e841b285e11daa2c147cf4de785fa51e208ac419082e04542a14d21841641625f6c49d0926106c20a872d03ca2fb2627cf5b189d328e1188f42986330c4627d70b1e8530c600f802713c327840454c0f9dce1e1477d4bb5893e3cc2548c78924f528265488a0896c7094cb704b05830e43aa571c4191bcd2b6e1e58bb49563103c571441f8e96107a555c47f28e12a96232986c953f0dec60740dd820e037254dc4a922892a46c1296f6951b019c8ad4a898e565832543c3cb2be529ee3468de881ab1de406a4a7588da551a539c16f2235) (q (ReplayFast.packedGroup 6 0x1664c16877913ca3b8a312c66b2c59138e22c8fa90519016621c8ae500b2138c94686252aae3c92271c461096a38fc9208e3b0c3638cc8a9958b0a4e2d0202ccae508720164909862528be2e1c30d8dd100ba0504020867d058e050c043822b25110166258858908c2132420784391aba356471f92410c361b4c71984832b163de446a88db11a60004004805b00b201ec42f88b1105622ec4ee958d08464a1c39285ff09ee138c29386f50a06156c2ac897d269e046c3a88e311c5a196c2b8816d21d20554a5580d695cb118425a8ae516ea4a349098f2528be3b7c30d8ca296eb118425a8e3f1c76186c36993691ef2236c025891b2dba09949704ae588c219f41638439264e010402e81410c4a547478f8db90c36050cbfa80871df62dd4115958b1eca234c57288bb0b7e4a1aa8ec5e10872189433e82c700ba050490980410286021c5ba822b0c3637447b290031aa60a22312c05d02820104a64980b0c4a41bc82d82610df607ec89582eca64f11849938e3eaa0b05b40aa54ed8426541211ec23d056153067518ea112be3aa2a5ed3531e4552ce0d4932ca95f4d4c792456b8ad6411aa3ccefd17da3c0aa38ce9b251a3bf2a2fc6d30dda3b8a882c4af2209512e75091011d35510e71f92131d4d50d6862895f031a149ca0ed85925f5506e88092131d354b169628f008b8751f446988bb11b6246c36f8461096a186c3308f79250e1ac42e193d6a81312d442188bd11aa60329fdc13d0802060c0e753f78a2a08d29fac4090f9a291c410849f0cf219dc3aa96af23e94b6e96d921aa7cb202465f53c580a2409c4bf92fb248626940c696211d89264e81388bb13264bea9d4c2cf1e414e66b238ea0a4df02cc9374e7b97da39ec720536b85264d7e57e9352a64f38e4aa2856727f54c769d48ff4a637061c94a507b830a2a4483d5315852611ec9fb531384be4f12222c4450d814c36b5c93bea60b02cc5474c7188b662bc6388f22a6073bc4a108f2aa5d3032c75252c9a79e56f2962d1011c7d4b06bfa8e3ea57b197c25252a19d465fd471d529fa4a20634c01529d8ce243ca0f6c057204e22ec04e81ed25f5157e3a8855ea40b481476f527f954243fa93dc5670bc2535ca584a7b89fe29ea79ec251264d26be4d78f3c9e63186c798526f82da2a3a92fc16d144d48ee88584a4927f431c49f52178ada217c8e39216a46302a49ca934729213e8e36f8fa291b3014425a886110c620ec45f88d9316d4886373941aa42f536c7784c27984e5512908c48315e92a3e02b8a8ea40f036c7f1840907fa3bd2902cbed1dc947bebe696f8a3d719948ef51e18a4e3f928e0c8af245946b64198ed4a35720dc8d851798dbe180c2108aa122f14696b1f9506a3175b4498951798cca561c8e3515bac7a467289fd4bf2e7144ee3329129a982551288dc57f0949280e0b88a02994f0a54653510d84c25022881c74b017a5c6482a90872b9213acbc145df9d9e177c79150eb87ae4c622efc5810bbe56b4bc19054842b009402f821503e943562c091f4a18f15fc33c84a4a16f24f477150a59c5a24e63358fac910f3b04a258eac8f1b221c49c878ca13f19c4918508b8a86156a842c7a317fe57aa841c7eb171d32de038845b083a12d4264938f196e2354469811b116222eca4f93a309ee149c241855a8f1f1ea43c745398a72592a83fc78116f53e8605e92e31f41418e9fa90aea08f19bc463504380364c6a81fcfcb207b4fcc82184a49e73015c79c5039a14a43ca80bc25f0f324dba0f6c18d04ca46b200fc01f03d9405600f961e9b03007c6c05013803e4782807c01f2885403600f925ea013007c8f74be7803e2f9a108c01f04210e5e00f8396822f007c08b410b803e042a074c01f01d1401600f90469fff007c94e4345803e0d127fec01f25793f7e00f960e9fab007c93746bb803e1aea4a4c01f12913f3600f90829f97007c9cc4fbb803e4daa7d0c01f25813e7e00f930c9f3b007c98a4f85803e40f27b0c01f2029129600f84a49eb7007c8024035803e00d27acc47f1f513d0e00f86a527321cf279fc041297a009409e80869e77030ca5a4f3984ee19ac8c54f33a6a24a6a798c25304da19ac91d480fa7ba236c47988d511621bb422d87810bce0f84493880f0c9618fc2128001063539ee93c85e711a64e3a73cc4bb0dc6179c99a4e6fa7761082700c56719b937d6b2d91be83231b6c0c84a8fa7ca490a007c26b001d20ce36f846110651f16b41953a8ae71b9c547419184e24dca007c3430ae2064c948884310be21d4007815680a7094c335827116c621dc82888751092224443d891325ea40fc9488573055a53b435a819100a60f843e2424b8496123c88a4df189fe00f423393a09bd34c2c4214d41a0aa1b1a694c4671935339e46e95449947590c9b44c4fa8b623544698875204e40fc005969c984f403c4694bfd896a507449e4bed8ce2291a0c7c4b502e2015c1a18a7d031e2a1c22d856d081e574cc63831b11aa186442f88c729b619bc001903727412a3e301931d2a0d2a1e0c98374891719ac1368253286a15b424596de801f003c1234a7da3d6469253dc1731c4929be3ba835894c3159c2f0859c9487122cb2049158dce0954230891494372a649ac4a038cd615b41a1887915610246371877f2a0202424fdc0510aea43148fa818d0a4e) (ReplayFast.packedGroup 6 0x3b122b4c247025e01242b48edd28fa60b4c1588d51d6e001443a81390a32364c8ce82551dda585c765456988c6016425a840f0ad21b7ca3e936111aa235c41d87450c6a530c03c803902363ab46c991ac8e8b2a8433e86651f5a4b243438ec11dbe4664435456988c612d49ba88d311764e8c46b883b11b6220437393610e8a235433e840f305a088c30c861d00f2046c08088d91b2635fc01982ab05620fac910856b04d20c8430085691c11364e28c957c91b31b9c25a825505560ac41dc83210246214c44288331b25091e097867d00b213242af8247101e3a5cb248e9a901f032c6ce8da10e0638ca2afcdb91b6a203a123c12f00b212d420782471d2e1b7ca3e88d51542199412a8fad2592474c74a92a123323aa21ddc2590d1d091e02c84b5081e5fd4717846128fa235455086652442095446c91d30aca429c720412f80b212d4264840f058e04bc6e48f1d1dc23a94974846127ba1c0c77f88d511ae38f4024883b305a60ac11180791d76000c08d8519233a3b3cabe9216825f0b1c12383bb047a04bc141cedd264a3bea11ece97264a3a6a097c2c71766360c02c8463096a08f46c88ed71f06579437495451dca3b7c94e812f0f9a0a0c963908d0eb2208211ec139099201c421c848308c612d420786ed3056088c9ee932526c2000c46a88db11a6368430b8881105622ec9d18527047a3de42fd94b50cba14242af4f799b422b948a38f78847b217c8a98ec51f5a536c11e8ee707b6098417281830f320eca8a9c58524993de609c855a9b073ac49928eac9767118c25a982d1dae3e0c9168f79313622ba1ddc247095e184490d89e507763b74c168eb693cb3a5cc168e92877748ac28b8507095e184490d846300b219c425a840f200a15944f28ead1b0636146bf86ed3056088c9ee93610006235446d88d311ae185c30e885f118e220445d883b15ca08f49d180790e2a04043b4858507761a94755815104c2222a4f2c0592456145c7d485450a0e12bc308921b0aa2012401c8bb313ca3de601c846300b260b437489851dca5514a598ede93cb4d84a618617043a27925d9d82d1b2127965729005012619c47a1871504c216140c58bb2901f3a843818e38848f01641238f79101e36e43818ea0901f050c25a91531d2e3a6c23093dd0dda235446d885f116222049168e9313ca0c6c30b91591d32203c1298265055618d42128421000613dca6d957b1d294566172818327da03d401784f72d2a4562407c6ed08c2016474c8253101e3aa494e86c51d4641542f0912919c6090c65749e580020024ac993a10bf613dcabd8e9529b6279474c515380b241ae33893f30e053de61238059087212d426484e31c5e38e47148e330906357c9ee86ed11aa234c42f88b1117648b471581391ef20c6c21f86170a4e41ac132828322a638c41308c3f05ca060c11b93ed066600bc05f97cf076645643b594b4a2a74f7446a88b1245a38ac09c88db11021bb412982ab0c6a108427b855aa0d719c43604f79808a00040049593274217ec27b919d1c5a536c71889e58306508a123c059095e3ea4308922b08b211fc27b85070a32145c7178e391c52357c71593dd0dda401446a88db11da217c43a8881048e0c6c30b8ae50e2a36042c28e3b1c5a05bc7124247895e40142b28fa908fe48ac28c8e2b09ee1844338800b0096279413286a104a2098415682471c620d8c1b2859e93cb4a7c05645c38ada58ba02cc0590b863ca44f28f791e3e51f446988bb11aa118425a840f20d63a9c02b8f5728a2149c33291c70b8a4f4c79250b78a224d62835cdd11b9a4d4c0528f251da21994afe4f7993ca01642e18f2928fa234c45d88d50dbe118425a840f1ef23a9c02b8f5726e651441e1c3c310db041433291c71f5a4b244364f799b9a4d4cb5b8f2493cb01642e18f2928fa234c81389e5216e3a9a4f2c5c31dc6132402c80cb13ca3c7c7808dd11b9a4b14836982d1d7927962e180590992032c7808ee3009201642e18f2908c212d420792c1305a3af409c8519233a3b442b69220922b01140dc48d99c724f3c71d43bd899210e41de46f582f20d3c0b245c380b21bd42e18f7926c64a122e1d2131ef24d8c0258e3d267e170c71d46f5a0d6132448a80cb11b23bfc9b185c328e21bd248acea5122a4a1a46cd7f526c61bd671789151c79016602c91531d4e374433e82c70dea4a2412e927313ca38fa37ac46100ae374433e82c72512097446c8f0124e638fc7c186f500763c944bb84250bf646c49a898c8a4e70104118888d21b652da46ccf1f251209742308dd10cfa0b1c21c84af00923ea4308922b30162b949398e3f24361bd475e920d2416151479280390d4a1d942ee88d9031a06848f98ed0a4e7097493982312b2d4a26a788ee2a50b012c02b92851c51454e02c936325124b848a9928708c21b6c25a861b25da3a6cb21958aa5c3050c8b0804b1ef14a268358e28a50f41ac74b51539f52184488284591c524bb4717511b80365152651d3d111792dd633a911a95cb19ccb4f405995ca01625a0c1fd1bce324a572cae513cb490433e82c726c637447808f8313ca1ba4a728f2c95cb19f416386f526c63c949a989e5a8be3b8c7c1982d1e02602475e46f588c619f416384b526c6374478f85e10ace551446a95e511da3c0425786112456486c27b920d1d7a)))) (q (q (ReplayFast.packedGroup 6 0x4bc02d829315fa016425a843d1e464fd479585e709a2234c45d949d0b66125424f857f0afa185ca1d919b2d3e482a21ecf1d2252551432f88d3025e49e402c43c380b6016425a92b70ce23bec1e194790bce49e49d543c38ce20eeeaa2927911a50a0e02d8059047b0a0c95b8da104790a0e77f83491c7908f695b86831c6504be02d8059047a097409781131afa1a0c7148f83050660e43748ea88507016402d823d025e09740898d7d0d0638a422d867105262bf475098612a8a4e3c75185e71d52102487987cd10d2593c13d85db0bae20843ac95a4847b016c1498afd00b23a946e4932f230245d405493951e4601940ce93292f7e3b3c12d91a11de241cc79583430bca2cea097d2b704ba044c74d405b80b204bc141805b047a3b5c22d83bb07863b7c2ba9435157653ca1e1c23d077604bc1418ed700b61b7c22d8057096a574c469902725f6490c0c6966f110d0eee11e8ee107863b94374823d1dc20a0c76b83bb1f0638ba1e1c283047a3b5c22d805b025e01645f687a3048a3b7cb7f85fb315e591475643bb847a04bc0a184b105063b5c22d805b00ae12d4ae998c711a6149c813843b25f63ab40c693e31fca13dc76f934f0637490c760423d88c21bb45fe805b8506132402d867d047a278c74b423d847a118c25a805b26ea234c45d93a30a4e235c41d8283025e118c03884c90872120c111982d00f2360c08d94fa847b016c33e8283025e0164264880f1d2e3a6c71486e72ba6235455084b5028659d43018e9328825bfc74c87790775016e141812f00b2016c11e84c90ad212c41638d911d2e3b5c80285790aee3e0ca5a86e9048a3b9211ec05b09920a0c2b4812f00b208f418d8093068a4c9477e431b80b604bc26482830ad212c41638059047a40142bc8577099201c421c84830b6a118c99282231b4252d41228f030bca310461988d71bce20ec2a180790236272a122c4b1213d016e16380590786016426482830ad20b1c097831b048a118402d8d40848b12c41a295a1251a5b8c7ff8e9920e63a541a186ed1439016e0a184c9050615a409784b50dda016c3a78da107d210ec27b93e31b09016e9ee88d31176235442f86ed008204bc26482830ad212c41638059096a1c0c74d805b087e10f400086172b264e842fd84f715ca25f49a78e991d2a15c4b528e932dfe1ea45e7405ba7ba235445888d3028612c4207852700b610ec74993ff09ee4d3c74a8571048a57f221dd6ff1aae14543d187a905c2288c2ae42459d2a22c442f8e9328264ffc01e801509ee09144be815502da3a6202dc5290a56149c46d882b11aa217c3768143096212d4000805b0876564c9d086050bfe13dc4be934f0aba3a543a885710cb6088427196ff1aae1e8c1e044e39d3235ec749816d2526445218dc439025e016426482830ad212c433882c7096a103c2718d5f1c6638a404990050aca15e42bb857b296a38b4a8386ed11aa234c42f88c7117619b4337867f2d3e185c18d8503087919fe6af84b1229228dcb7f96ed2c2238ac718816b2211140e6ac8d5d0b12000400495932742181427b850312fa38c41a19504850731fc14189e5025e19fca9a8ec10dbe3d5cc638193031a149c7f28ede8cff118c04b937511a6409c45d92fb28a206342938fe50cfe253ca17467fa6ea234c81392fb031a118c45d94510a4e3f9433f8dc120da60b475c467f88c64dd446988bb28a2409c97d818d0dce12d420789930b8a4cd4293937511ae20ec46d882b11021b9c23182230a22236433f8d7e98ff2794141812f24823b8416392411b9241b475d803908c612d463f8f230aea363ea4e8d8b906e449a63fc22324823724a9a906d1d9e3aec0c9803923d92796097828307d74404a9a92411c7a38b436f8f5703260634c6391e11c750a0e63f8283025e0fac6be8d7920da27921f5c049025e1444a2c85fb0126362c23d925307d5362e024851128b2182c2fd84630a3a12d436f947d11aa236c46988d7154220ac45d883b2746149c6bf82231b2221ccc1b93589aff01e432e811b302131fe141812f009244042888e2f28b21b7c63f4d419d4637043814283858e04bc02c828324823724770906d305a3aea141c2c724820a0a5d9c7d301f518fe0b581830b3a1e0477843c39b223a5c3818e2e85073a9471e8dc90e05063e2f09740825f0f0c0c7812f0506118c02c84b529e23b5c7c195e50dbe1ba4aa292051dc10f0e097863f07852616a248f1a8c7f04bc0c78059096a103ca78863f1dc21b7ca3e8f5707ce0d5e1ab98c68c7f118c2578fa90c2248ac2a8921b1d5a00e431f86e9130a3b94aa28bed1dbd18fe2319361298a18d431f8b8291b301e48e682b08e8b2374a5843c3a9e23b720c7c18f025e12d420788d91dba1b7ca3e8f57318e4d9c1abc3c311a9063e097805700b21d1423088d91dc23b747178ed70082050c0c786e91dca2fb476f98af0bc22a1c91683571d823ab4317915a831f01643388d8f1b16015c25a84d326ce0c6c46a88d304ca185c4589027245a4bec756818d22b23b540c78ec11a821e1a46cd4f1025d1d1609794f11dc23d647174569a5d23bfa123c7d3265504be25a84c9081e04bc33e824708c615a411e80cb1dae3bec6cf86df28fa2ecc111936111aa236c46988d71d62187444088bb107604e49d1807902022364b1186651f5a) (q (ReplayFast.packedGroup 6 0x62413082e507620ecc1e2835a840f0984bc842038ce21afa0ccc7d3125d04be3c186010d0d049e2b7904681230984a41405b8c0a13f42104059825e51f4097866500b202441138203024e118c02d829315fa23544698aa1204e22ec97d9451031a149c7f28dc11e4e1b8c7c190b71df9016604882270b12080c0938463025e016c02c84b513f610246df8dbb28fa1f8c23184b5081e235446988d7238e409c45d897f107640ac97d94510b661f1c3e7820704ea0414273852d11d2239c437889311f606642f48149029a0d6c66a931705070c8403c4091825e51f4097805900b6080c33282270b12049c231829315fa12d446a88d3154222eca4b93a30c2e149c14180911afa53043718f83216e3a6a048c203024e04bc02d829315fa01649978a8d1b823c9c994825104b6024477742838fc607b4a604227825e51f41138203024e118c09784b5081e23544698283238e3c6c2b2949c850712d420788d511a6409c45d902b25f6514436f827510d9089e101812708c604bc02d829315fa016425a840f0cca089c7518ea105063aa437185e709ae4cd4469856d11764c3474a428384063a8c09780590cca12d420791991d2a3eb4c1442278cca4cbc8ba81ed1e3606747938ecd0dbe179cb664203824e118c09784b5081e080c113812708c604bc02d829315fa0a0c1ab8d7d1d5219943718cc51f06235474d8aa1216d0d5e113812f00b601648c095cf0046005c0dc86650caa016402d80a9024e04bc1498afd1b123aac99480391e790a0e097947d025e016402d843905262bf40f68665044e049c23184b5081e235446991c71176578c9d18e950b6e54d474d803b196d089e097812708c612d42078283044e4e62141c12708c60a0c0974203a812080c8e34227824e118c097805b05262bf402c840f22ea06740f682270dc6331446986652592578c7654227824e118c1ba41ed815245d42049729234208bc7b2412780b607b411381270b1204bc1498afd096a0d5c0208231111a008c0dc838309c614a437184d311a6409c45d92fb28a206342938feb1fca370486d4383a426512cb3a8e9286af016402d81ed044e049c0978e3b078615d4a1a838329e5089e22c84cd1f660ef2101c43d289a234c81388bb25f61714a2841278b6a07b4097805b052601641ab809700ae0fac02082310286223402f85030a521b8c2f28cc526e62be455b88d304060c9445d822728a2049c4384503afba453c7fb817b03750fae0f6835707d604bca0484b5081e38cc8e3843d289a611446985c530a910f62dd85b728390d5e0f6812f00b612d41ab8041242608c4a0d888d2cea008c0dc8e9286af07b4097805b1abe38a405286650caa38b20f6c46103d908f690587d317c907b621e8057047a04bc02d829315fa016425a84e30a0601041188143010e14ac1ab85290dc64dcca798265093e503cae990db11a63fac2e981ec8a53016c02082310286021c097829315fa37542944357825e12d42078f1b1e4e1b8c26b8f5706ae617a295c05b008208c40a18087318a04bc1498afd1b4214a686d8f57031a3faa281c23d087a138c097840f1c7238ec72086650dc639e42b294f289c704bc02d829315fa0164204972927ea38ec7b497dc887b08f402d80590abe0f0c21c805b0462484c09784b509923ecc0a198c52a9259d44198e932f4a365a1e1ce29265e38ea11ec46104790e0e3718e4086eb04bc89d8f20847b103c25a8059025e08f4141c28311a651f2141c12f281212d4207902711764beca2885c5238d08f6b23855e825f016c02c812f047a116c1418f8306ea0e0c1e18f23286a10f21e1c23d08b60a0c01d812f00b601641ba838318e2109422d803b1f06015c25a8439196e264c8d54383807619c425892450bf6265a1bac283047a116c1ba8f1d30c255149c78f230bce0e0c795437580b219c4141823d00763e0c22d812f00ae25dc212986723550a0e11e845b025e0164141837507863c8c2ba943529e610f63748f2a8787016c1ba8e3d046201046e48283025e0a4c57e8143111a008c86d81b9039e3aec0b5817b260a3b3a1bac28300b601641ba84b128660974c1c83c30d06418c6e043c39c8238ec50c834486eb016402d8283096249142fd823d08b604bcc578421084a13dc01e84b12866491401b86090c1e0dd4341814307d10dd66af8bcf1c550a0e11e845b025e016c1498afd0506372471e8f1d06ea3c8c1c18f2b0bce61149c7818d11aa234c47688b1117648b4a288ebb0a4e458c09a85df21b607142b6863e8707372411e845b025e016c1498afd27ea01621bac23d08b604bcc578375150e48b40c68ecf02863aecb118177070628f2141c23d08b604bc02d80590ce20eec71c82831cf638ea1ddc67127e61a0a141c12f047a116c02c8671077638e211ec12f00b6016411e83c3050610f477f851d095a138c7918575278250d4a4e8ebb1e5620dc01c93f1043a144486b8125257e061c86387b289c704bc02c805b047a0f0c141843d1dfe015c2718f2b2a6a3b3c62088dd2485138e097805900b608f41e18283087a372477f829315fa1f8c8368ebb0a2254d4981926f1d9d10f6038805b05262bf402c843909924adc338825d096260e492294331e06120c30786090f2e1ba4527903d1dfa4f144698c40847b118c11e43c3825e0f0c77f8f1d1b92) (ReplayFast.packedGroup 6 0x4e451783e90f2e1e8c16685770782158c96d84828a0314048cf49fb84c2139c017984c93cb06743c349e3835643e2280cfcb234513ee27d85011221157e863903c87c716fca2840af8bc63c6202dc0591e2202bc95b805a815f0f8c02d80af00b210e44f184830e423be402c89e51dd6015c26086711c6e27ec789855f1d9205c41a1819314f9157e0228057017a05dc2af90fa93f7016401d8eeb00ae4d0493c80fb1d9220dc4579055068601dc212864719b52796338805904be060c71b803b2d22619c45749e38776016a4e5d05526310f8e057867100b23be475a845d07c5016e33e805a932f0c8c628491f85b2247a4bbcfdf0e0502be33e80ae92971c2c37c8524925f0f84473c25311cd24a632d91fb2455016e057954b00b521b650c812503ca4dba407c0bf017a161a30ec95b13220a9c4ba456b812a02f401a43e3a4f2470202dc05b0ad6602402c8edb1c6e088c2328eb500720f8a2b5cf5900b7016476d84391df2586402d8e37044600ec1f1d25927e1016e21c80591df258647888edb10da203c77580591b5e36ac02b84c1081e24dc4738843108a0f741f083df116215ac45f8f1900b651442d98bed0c3a18641f18f1291cf015c260893704d64c844248845110222fcc3282ac901f01644078eda90db016476d886d00b23b6c788880f9df210e4b0c894b1d6a015c260813522b254cc45742a9b0d61b02057c0af05523a922c8c8e9227911f67e589290f690aa6057892e8253025496e84a4815f04a423e8977015e016421c8dc51e2a37241409059015602a41548443892e137a154c0650502454436189d307ae5efc50740af8b2244cc7708591101e38f4111846500a237246e28eff11ce00ec0229215207613dc41c883d106e217c44088bb132e3bc44ac8f2b05520f6c09c91312462390c054919d1e4606347b2816b1d9e43a4057813e8553088c232805105520ac4132862f292e110c25e852720ba3c8a4cbcdc91b8a264e0c19395268525de23e89770b220a0405592131d763c7471e846512fe0634afb819d1d9d25de23e897692b31bac4ac49778b223b8475d8f1d12ee38f42328039224e20e4458922d12ff44e477f49779b923714381459180b23c5223ec1290b2211f44a7c25d02251d46b338651171111f63a8847c81d3074c0228093141e5bcc0fd80e901be038c8c5447db01201647888edb008a19c421c8ef92c32253c775847d1c6e014401d9215224e13dc41c883710be21d445d8139233a3b241a1817129a25eac132927488fb016423e496583f60b64628494f80b236b46d8870304c210e402c8ef92c3223662418b0e8b23164412e88d891272bfc57d8643160121be01a84f3018d16463a885908f07008c0b04751895644bc80245f989fe11749dd922c8b23024c338859124d6159425780591e2236b476d8db11d6a184491584f70bf2098477581731eb238dc01c9127107223b490c867f8ce21a722fcc0930ce249ac91584eb00921844257886f0d4a3d0c7e58de7144a17e4905459180b23b6c75a8ef9007a10e4b0c8f11245a22e441f91270ea111f66d6867e825304a44a7825102260944449412988fa04a42c8805922663c522c8c2510ce24aba094c47d0b223a9423e859104a2016474f8d490bf610e433888e91d363a5c22e88e71c52221c17294b913a604a22c8c0590f0616441288eff1dc22b5c172845d101e259471e480f9b8a01144074783aa96094402c84391db63be4b0c82531dd60b943c1807112cb014447392150bf613dcc2681f728de074420247519b5a1d4223ec25108fa236646c894f9d4a24be02c954b1d3d23660898893850237146e488e2906700ec984842488fb094402c847d1066224c74f88d91d49224e89c807100b2094404980491db636c478a8dad0c2248ac257867123fa49ac12986a509d63bac7e594a30e2a379c51285f983a617e43108c9303f920ce23e80511126552c78e8eff1dc220cc75d48e9860e274c514489380a2016444948e78076471489348939db63be475a8f11106713fc90a447d84a20164419847d1d3e224c46c8e4891273194752447d84a2224c23e8e3d11b318446a4447d88fa31946e448939c6e21be7ac8f149067016443788331e22552c78e48879d2e21c61298e9890df21bcaa58ad690df3b6c436c2531dd520ce02c883308ba3a6c77c8e331b3a0104407483384a2016421c88331d3e3a6c7498d791afa3a9427f803d095635243388c2b26de183c30487650ef21e9438a8ea9190a3a8c50c8ae29067094421c87831066356c7158e3d1c6612ac6a4867109fe00f4615936f200a183c30487790f4a159420f8e412926178c71d483380823f7c407c481278e13746e4478380b236b402c87519c6e19fe6d887028cdf3c54a418f188a3f061409c8049095a147cbe68a4907d2403ca1d466d8502410232dc67104c24aba32ac565249918fe09c8d92878702541e14605a336486a1e1c0bd052611ec024825b05ca0f0cb79860b272d17a630883568bbf182cb4f456f8cea28da2b4c0452e65157e33892788a5b094405a452b84224ae2294c2312ead140e12d977689cf0b940c193ec89c7061c1f781c889af1dfc70c443d84620fae28a8fe08787595c8d195c8877b359c38a43838f2616a21bacc2f0c9634121abc7af28c909d62589562844f180c4b241898f5e))) (q (q (ReplayFast.packedGroup 6 0x43ac16282c108ae11640eb82650d7a51bc27b855110422dcc8e291e09a9b17942f38f1a97b348447934b739dde3bd47a084b719f61794700473d84ba5824022843b0d3e41d49228499129e19c49f9829315fa31e44d0821b254e479c66091a7006a3534a1590eb03ae462c2a885090e7a1e445b9921717b149460b88ed296e73bd42f28b7315f2192c5bc4f419dea3d0467d973a934309fc98c87cf1341479e12e8c792c12011421d92450932253c33893f305262bf410d92a7198200d48d3942b21d6075c8c5855128c531e6022968f18f1086e0228023005e02ecbdf81f505c20c4cbbd821a998301148d38313254e14ec8bb811898f301149f6939701f21524adc84508d233afc0b98f20850b19c49f9869124120a1254fd1e718f22a7c660836719b1440e04a80bd008a469c8c6957e88770a4c57e9103087633369048ccca43f471468586e92821486e74c8f332899486623684671ce5342e7938f031e42390401d9476972b342c5ca520984ba0be48d6885119fb07a434f4ccd8ce24fcc8f78284990f112c2b1428584ba1a7c9a88a0d050a0b1221dc67127e60a4c57e981901821a44307924f08760a4c57e86910182025433893f3190e32f611792a71ec1321e338829315fa4fcc0608c8704ba4822635cc6b197a33341b98cfca38b471490bc5e52423178479051c5a38a3c6a65ec38106f632f2635cc6b192e0ddc63e520985262bf4902c2c5057e100c0df81c304f64a9c90183129e67234c8139425009a38c2348c0c10ce24fcc12e869f26a207dc142843b84fe067c21d4285af7e22b414240c18ce24fcc12e801b005e030406281f503fa52d411797bf2ef61a42643c67127e60a4c57e825d30323ccc307924f190e52fc0b3905506a2558472a97bf2b3947162f38f26a20719c49f9829315fa0974c0c80bd02ee4714799827f033e183c8819318a3fb097434f8f3310a208bc92d51ef84ba183c0f489d905893cce799869ea35b09fc8d651e787b6626463c51e1965e2c4c1c0836716f622b459d51cd961e2cb41c0836716be22b459b51c5817a01141498afd04ba463407c80f12b721524228802500d65efc0fa51ada6320f2c15e51abae623ff28d1c27f26320f2c16050eb8ce24fcc8cf827f21d5467ead292a708a1463605e809505d60b8492792e325364a9c7fe869e908309ac420516388d648b28adc46b01b5210602684c527e2210404e400f84a6003a8a9c453228f151422b513b8f561a92898c77506a9063e0c79544a23b44745305129a0aa48dc1aa4e6388ce398a88fc1ab0fae1772624d29d14da4cb2616cc49185943ee2389466a17305cc8f245d38502174c8669319216f0f5c9b6509fa49e4ab2836cb0916160d7c586505d8c3e1afa823d36d2631312662487eb1895140625785010d3941060c193a6a07b01a49284a75807629d27f2c3e10bca42e2733c6ed1ccd3f86026809b031a4572538c4b714e213422e9c281200a43342e993189fbf2ddc3fc8b7891fb14d429d88fc8b97149c2e542df83060b7a7c1c1732f452a368408471002e00848c649978ada05c45464203932e080a7bcc25f29093da63b788189eaf12dc7a4c5e111f13d0e8b78eac9e7b44047834e7b88f2533260ec4ff183939e60d292089c9330141894c3d8dda30f247ec44f19be423447e8a629c332c447544df593a61b126dfc5e10ace447ca584dbb8316222c4a84d93896e12ec7a44abb85922aea6c2c04505ca060c09593ea9b070ff4bcf8d7f83d2359a6bcc27f07e20b026b3c2610ce202443d28c2b07660eb43e395a89a931bb4b384d4181524e5490e9231243e6202682c84b014133562f1856723c931fe09a817718fd32de33890f30f9a080c10b8d53050d063e46a88ed031d31fe05e813b0082071cac1819b1be931c62b3817319b931962b8941698671c2c0634bfdab5658025f6c4651c6d2e26b0c8ef88a73069429c45f584fe17d45144afb95660732571cff5018600d255dc4b1049705ec1254a8d8f02535c2f386e9099d29ce0b88a9c92b30984ad749498d363f2c4d1492f88b629ca125c57b23cd016e1258059087219c412e892f1d3e024c140931900b612c4c1c894911d24912497c059049636c412e84390ce2016c258983928663c6450c8fbb1e2612c4922860905262bf4a198797146e1a0c507934f151a492a21dc9cb02d1092e21d824b012a0d1402d424b80b23b24125843b125e016a49ec13913f524be25897a6849710ec02c8edb0ce2016c75a84b11f76024c74f893d04d6210c42f887504965684775424b82da0d0c129824a91cf05c4764443b80b6016421d8f1311ce10e4507443b80b23c4c473805b026a011421c843a91cf016476d867100b63ad44738e370072256474f8abb1d9215ec0bd95352e12538c77c8eeb1e32117c4974959896201646d68edb1b6219c48028a7d0aee15e478c8223224e52d441e820711023bac129895891cf016c02c8eb51b5a36c433887031d3e2aec764857b02f6538c78c88e72e123baa473c0591db60f8402c8dad1b621c0c74f8edb08723d6477c961911cd2aee02c80b3151e05b4775826126f92ade27b8274951b05ac71b8ec91cba3ad221dc185037247bc21d4a8797ee1b0a53ec4b1200a15e412286090c1e531a524c72124212876b7f8d57027214543d19348941f12c428a96ff1aae) (ReplayFast.packedGroup 6 0x8dc327d71503f50f4e1eb83d30d8518be33e82c70ce24fcc022862f03fa00bc0e8956a8c5f19f41638671008a04e49f6802f017607ec0e78541a7e6582c203908d0567406c15943d9a4a23c8216dc8231daa3bd437785e528210a1639a8e4a825b2f8c5e98bcd17aa0edc5e540fd817614ec09695d7023101565688ac1159a2b14393831705b626a4495862f159e188c7278ad3100e1c6a016c25d00aa03f401691ad134233f207ec05505262bf407e8ccd031503f602a91ef01f9086e78881731d6903f65d8825d0d3e47f4428888b1c0100b602a867127e60a4c57e825d043604e417092a7005a0a140f480d301fa0afa142c29315fa19c49f982e1254e04e412e821b008a491424c8f9f234e075c189920301a706fc162402d85262bf433893f300aa0b84953813904ba086c022802d1dd660648c680f320e64f3408980d31ffa0ed454089bf13621e443b289c91eed034e1498afd0ce24fcc17092a704ba086c02292450932034c01a411391ce3c4202ac25d1af20152060c69f26f2452a02ac25d005a19c49f9829315fa01541428113031602540608cbd2409044e12e81131dd60a4c57e83d90a8222b439e8bd714ce1024556931887b30974089867127e60f64456873d17ae5efc5338409034a411a1ecc25d0ce22a04aff864f13660f64445464fa7e64154839815f2ac232f4ace87ba8a830974aff864f0a82222a39ec25d115a2f442048bd68c9f0974aff89b320e615060608162850b015412e8113005a3bac33893f305262bf434f9351050a07dc456818b2f7e2f5c2048a6726322f249b6405584ba00b433893f305262bf4022821b063a150409c80f70c9e08bc65e92a715024f341da87910eca015478c464f808a0a4c57e81f5058a0afc0128403037e03f22a0c25d0ce24fcc18e817705262bf410d8113005a4e5c0fb82292f7e2fe48bb914b279a480c0df95150582115c35e882108773bac8f080af9e2202bc789441fa49e058a1ecc0c102cd034e0eb9462805b19c49f9829315fa097421d802d0c1e034c0c5804507b2037c07781df03d2393417091ad254e3ff42cb8a8120221e443b283c12ac20c4c29d855c87b309746bc843b01a6062c022867127e60a4c57e825d04360f6420181bf03864a9c901977b29e90f6612e829315fa19c49f9843b01a6062c10d8045005a0b141148cbd22ee2a0407b83b50f2228645fc8ef517b247821dac509296903f6901977a81a70ed4069827f07e2482498c905507b1034e21d83b5111600b4307829315fa0974c0c867101a6107c0f48bb113b20af45bf80fd0c9e1af42af8447092a175a20fc43b20e6034c1da888b005a183c33893f305262bf4c0c83d908122fec3ea97bf30a215040d29319083e17621ecc0d308760ed4445802d0c1e0eec4a7867127e60a4c57e825d256e2f5c1b783d9045e1cf45118b7287b30eec33893f305262bf412e82bd04ca3a6479984bb09a61ba477a8b1110d247d43c8853d2969034e21d83b5005a183c4a780d313b24b2c1768ab303910ed6022802d07b2077c12e829315fa19c49f981e9235a086c17092a7006a183c1da840917f629644c843b5805a0f6412e81e9058903f6a8489be81a700b41dd843b129e097495b83d91116034c13f83f1263241545eb8eef1d323bb407e836f88da119c73440fd984e38947b584ff1ea5034e21d802d07b2222c30783bb129e19c49f9829315fa097495b9073076a034c5fd87d503b207acbdf985101fa4c649b6889715021c2c08591e31732304c1b78bbb05e22e5a5cccef51a321ba45cc82f117d11f5612e8bd10fa93006953845929d12fce95d845097a31a5401b8a011f962f1e01581f48fab1f544d9cc13178e53545de47d59dea1ba45bf82bf18021af45f940d391160a4c57e8bd71dde3bd43ea822f03b207acbdf94f7254e26cc08b810b08a2116474c8eed0dd2309c71280d31ea51f5615e82651d323bb479986e929610ed621d9073005a0eec4a7867127e60a4c57e825d08122f5c77787d50f2252d41da803704ba07d4012802b202613bcc3f8bd08fab102401683bb129e19c49f9829315fa097454087d517a207640f597bf2012042c8da4bd1857a099490d85e11dd91f5622c8a6287b319c49f9829315fa0974022831d04fe4c643ea94ba863b01141498afd043603c4adc8cdf22ed00b621d867127e60a4c57e825d248a1a7c24c9075005a0c740c580452c120f6410d91a717a20c4a1ecc27f03560f625fcc2292f7e2f468bb8e78863b00b421d825d0d3e491424c867127e60c744d08bd111163d025e8c29315fa0114b04821b234e33040d2916a863b00b421d825d0d3e41d49a8867127e60a4c57e81f7045e0c74445873d14ae2dcc1f897bf179315040d285d896e72f5c77a86e918022f844048bf08e7b19c4b2783b588125c8cbdf431da72e01140fe802f2b72240a016c43b04ba1a7c83a873d0316222c8758b73076a09fc1f8931917ae1f3c1918ef50dd22f145e48c0117a22fe45f0831d005943ae445818b1e832ec44288e01845e518a5b9c43b0e7a222c0c5825d0d3e41d433893f305262bf40fb97bf16e64db436182b717ae5f2477a4b7388125c8a39ec25d1af21cf412e9609008a491424c843b129e19c49f9829315fa086c95391a71f3e0c4c8bb92030ce24fcc8bb92a702d609740c681bf2a2a)) (q (ReplayFast.packedGroup 6 0x46640e6815902b60674a34869b154e1c5409d82fb06760cb415493971986111c2ae84f701ce2f4e07e906c95b3204c2039561046d2ad65ad8ad916ad015655a8054804f1504060802d0ce2009c5e981bf141a204c1fa92b111c12f4e060818b012a19c40e6815b28d21a6c0fb88fd97621062013c541018200b433881cf038e2834544881303ee5584361869b004e29b22a0c54111270104aaa47d599ae32fc1b58d068a831a7c338869d095e4ff49f980c1005a1f540f081e31bce28942a0818b11fa0c0c44948fd9c9e2f4a2a0c6710cfa073c50f85408fab030433893f30faa062c47e8bd5037e0fd42038aa7254e10645d8854b223630148474bd58ce24fcc0e6882307a6066c2a58759180a2a9c18948fd81821f540c593fd0ce24fcc66f8bd317624ac42289819154e23f25e9c823103206fc82a81692c4e0b4c84647d5805a0304338869d095e4ff49f9867d039e071c1fa8407143e1f545e684190a96205460282b2979b337c8cf4a1fabb2287a5e5c81f10461f3c8884bc980365a3a39acaa70ce24fcc04a98190e6a1cdc4a4925b2e311cd6553867127e660640fb911b0d365c640b48fff0dfa1cd439598690aba14ec9ec4bbb805a41940ce81c886df0dbc77541618ed2067416981608ed319c49f9879d0f22493c8949778804f024c7e5867128d20304c0c93f3170a22b401387692bce11f23b4c67d0f3a1da4b7b904924551da650f871509de13ac2ae4027833a4ebc0b085830ed20b4c013911a9753044401a4b99a34e05a482a91290d860d4414349cb82c6059c8d38a6d13952e161e99638970752fc0b1854122352dfe82a923720e51d863b080d496e7333c9f28cca9693202c3f98d0e8fff3bac76a8d4b0dde34f23f3c7e70ffe33fa5a3d2192eb63f1250fc2c7143e35bc6f28de11dd6456c7084b1f97c62f2c5ea836517992bce6a981cd07ae321c36346359dca18d4581864b170918d65788af3168e18d45a44af385360d9458f4af195e20edc5794b3f967e2e441b28b4c96570b84594c1c7244e073a50bcb03142e2c02570cac315a62b541db8ac4959f31745d48c46959b0f5c20d49a1839a2eb41eb89a0955f3b941298ef4955b15fcb4b4a599c623b9cc428e989393353405749bf95c23c9a4d0c20113410f665ae87e516c104b677a83d9025926ce28d80f49363011404a80bd234e5ce24d4c74f2bd926865ca8ef4930f57ec73b492b987a3b6c3758f18818345bc06040fd81fa0d9ca2940fd96520dcc59a40e79dd63b5477786ed1b7e3bb2060c0fd0ce200b406082f907a6039c072872703990b6e1e993f32e320d4489440e7805a030433883d3144a0be407e804503f600bc3938fbd01ce0732077ca250831030601682db01fa19c49f980c101de0b8406f80e5254e191c39ec73d11c355843ddc9c70d851cf656d81cc8c8f1a7434f8499003d03be01682db0ce2011409c889301de393c39e945681df19c4016804505b6224c07e93f30272030407780e10f76191a449c2fb03a204ec0fd47bb80d6480a323c31320be106644984190ca2191c5c1432386ce335a175c069228e49b2077c02d05b619c409c80c128ae417c09d40c1805a0b6c07e867127e6030417582e101de03943dd87d50baa30142ae828707824c643e3832327fa40422ead5a52a2a1754ab047d5815248723ddc2db0ce24fcc17092a701de037c1758045012a056c8d3801f11c21a7c14390110eca4c62060c02d05b604e406042db86061eea060c02d0faa03042a38c050e7903063ea80fd037e05dc839802d0ce20b6c0d281a9196e0304473d56105670a1c36140c181c20acc33893f30baa1f4c602937901820c4c154869d04020cfc24c8eeb1daa0dbc77a8f5b0dde112c5ad42db81fa1f54070802d037e05dc839867127e6606416d8de7027606ec9c58d6500d23d6c34f8285104210ec41088e7187a2c5c4348b4a91cf3bbc77a85e52ee121a61b9836119710a1635e828509d2115a16dc0450ce24fccc0c81fb067e07447b282870a124c6414282da8fab00b407e8177008a19c407b9457017602fc09d82fb06761f5414381bb036e4c623eac1bf062a1f549ec855c8fab41cc33893f3005a606435f87d526da0b6e16d82011dd50b6e16d8201965608041b2837716510b6e16d8eee8fab208c3e392348f770bdc11b8dd68e7b393c95893cc8e37112c2b0464f83ae078401a84990d4103f633880fd07a6143e09c81c68a032b4456686471579044e0898eea856719c49f99819095e48ac280869d0a1e0a1455786c281fb03f417082eb059a19c49f9802d303204e415980bb017e0c4c38a95610f8e102c0e742b3805a03f416682e10ce24fcc09c92a7008a03cc9e6864f059a0b84159813903a2076c143869f26322b6c0e7464f808a00d4317c987132a190c4c842b38ce24fcc15980bb06264b1c31186c08567024c02291a71eca330209dcde7056608da07ec671005a1c6c07e412d95820da456140fd805a19c49f980fd0276379c3178eeb008a606433e902902725e5cac093ed01ea044c011802f017e4f3483981fd0a8204b434d87351f961c5209dc0450c9d03f6022813b045608cc07e831305a6411207ec06301f904ee022967903f600bc0e880f102764aa2317c671005a18bc38dc2f907a61c6c09a81c50e4f0fd452e83cb26311c6e17c8307008a) (ReplayFast.packedGroup 6 0xdfc5998385161105d65608abf07022b520afc9d91dd63b540af888b0292107c37681a103822cc45c68aff15723bbc5bb82210bc205d2153c01b2c75057e55f8ad105462af2096c13302c22a9c33893f3004e183cc0c82a705da04b434a9013207e0304c40847c825b04cc01382a72eaa07cc0f4802d02c22a9c08495ff05660da434881c5111604b40af89ca8567009c15381e9005a04241b642a7805a04cc0b08aa7021219c49f980270c1e1844c0c867d054e0acc34a9013018229ba159c3731dd63b541b785010fc60acc3768b4b16622e345ad8723062e19ec2c9831e854f00b40998aa7021219c49f980270c1e60645eb8ed5054e1a54060888b0567361c55f42a797ae19f428087e3054d04ce0848671004e00b4022982f02660acc1bc8b7f0a830b843388a3f2ad24fccc4192a70ec22b6c2a0873c8ec319c451f93f326de57fc24c82e10ce24a9c2058ffd0b9302fc66494b486f3009c15981e9021200b4022982f02661724535836d86d20d8e3b0836306f20db459a436396160d8c586476195862afc1b08ac48b93009c15981e9021200b4022982f026619c45bf83690b922b0c562836515a90da67758ed50dda0da2159c109005a0114c17867105661c6c0fa802f004a0074adc91d127d91c6e512833302750ace0138109005a0114c1781330ce24fcc30882b30d2a2dfc5eb836f0e3652d45188fca8e3702fc07c95b909d625e480942b3804e042401682b30a020dce3c58a83158a0dcc56045019dd63b5477a8a1f0dde53dc1b4cb4b162e0a8457f42b3805a04240138045305e04cc338867d0fc62dfc153cbd70e3504ce33893f30c1e606492792e3220504b6049867127e6183cc0c924f033a4ebc80994bf02c64154280801b005e04b45d881e913b22e5440d8ee502662abc5d78bc5054e2efa096c1f506760ccc5ca881b02662abc68b8ef4821319c49f980270c1e184401698190cfa07740f781f10d321a5c21b80c116fe04244458161255a04b48d3803500d20aa45608ac308960da41b78ac6825b19c49f984f30222031ca5a8c0505fa0c243b7988305650426013860f03e207bc0f287611c862fec084802912b62654adc8a0a82131d84013860f1c862fec01681ef0d2e606433893f30d3219f421b80c116fe4ab42af8bf7021204b45ed81131a9a24ac69e8ccb06d6338a3b0c671004e4fcc34c867d086e1a5c0f7876107ea101c09c80f52b024ab495383b5279a3da23b0c67d005a009c0f786973032183c33893f30d3210dc0608b7f0fc6080438dceeb1daa1bb45a58b3d16621d845c641099dd63b5477a8d4b0dde1ffc69d87e51a7d030604a909e80ab2e5477a8aaf167e2c3458d83b71615009e8af81090ce200b40608aa7144a04ec02a802714b2062c38d905e95a73fbc56988070fea2e4a52cc109005a289402a88ad14b1086e10d8eea95a72e2c3f88b8e94b30424338802d01822a9c512813b065a009c52c906515e2222c5688ac515a62b0456188071ebd2bc60848671005a2a9c512813b065a015457884950d362f2494d4af1821219c401680c1154e289409d833905f6009c0b08f8508361b0c5dd828695b32abc541cb0d2e3e2c6a52cce4f180a152c66f4691958a2b541bd8abe80ab19c434e84af021200b40608aa7144a04ec196833906760bec0139065143e080482a83550d862e5438586f9050e1a442928069014e0d4c0ac8054943f3bac76a8ef50dde23f65c68b8b0ffa2d2a449cbb10a9e155c95884508f7720243fd8b4e8f3b2cec5a2836516f51da65a38f190c96342a39acaf116050cd658687fd1635058604a8dba82671a4477a4109804e00b40b081090386070419a8727120104260b080c10ce24fcc55398190212062c04a813326fe1da2099c6710d3a12540b080c1021206f40c58133028a14040b488fd22351406894877106a2558472a4109839605845538671021205143ce4161805a030401381610a02062c0df87bb07261cd23ddc9fd0ce21a7434f84950f7655b419587268f77446c958816922521dc41e287ba8a0305842808a89083114060b0802d0182009c338869d092a224c280816302ca2a0c88d489387a6102c19b84188f3b4fcc1e98313179a15346024161805a0304013867127e660640e7818b02c21c6c553879d012a1cdc4d18949249e1dac92d81688f3b03040e7818b02c22a9c04a867127e660643b4c1f70d364ab4927872b08311c6e33883d3034206749b68541aac229b43614161818223f40b0444d889a1c6a0b0c6710d3a12bc06081cf031600b40e6810782b206741008eeb14b23b52013c1070286009a083c027005a19c4083840506722894181813a820f00b406080270ce24fcc0b081c107ea101c7098aa7254e041c40988e6820f0fd40e081c30ce24ff42a08647020e01f22a0c69f0ce22a9c5c18501911614020b0c0c1004e19c49f9981902c2062c0de8095154e15043ce937f249e07dc34d94688a834ff4411881f17621f3c3e3911b2fa905860608027303219c42a0879d259607dc34d81cb07a605845538769285636ec2af41618ce21e4401380c10f3a4b2c0fb91290d364fccc0c8315200a05842c387131a81150633e80c1004e19c49f993fd0d3a12bc50f88232e462f2c2a78c04804f224c2a087910f3a19c49f980c1005a60640138a2515b2073c0b5818b012a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa641d542db91363c8416d8593015e1bbc742822315fd164e7cd85e51f290cd633893f32ac21ddc79d83128217009c130869f06da07cc0ef82dd059a17ec33893f3095e1264348810b05471f1c3e794b5254e00d406184f11c91042e338802704c212bc0af869f0bf60db416e81e903be07cc31c8691059a60644d283c1075e05e42fd93f302160f5414a8ee5270a0cd490f80ae852b44941d5829505462c8a19ac3350b25042e24c92a70fba00d438581111376031c085855c8d23207c1e085408c73009c130869f06da07cc0ef81e905ba0b342fd867127e612bc24c91ad21323004bbd81172b821af4c3e83c107690fb631c8ed286db009c130869f0bf619c4257836d154e0fb438d8a2502760eb419d8541104626922a0c81b0ca10a6614c8aff052a2c8a1f6c02704c22a9c34f860f0bf619c49f984af07da0fbc1fc840114463004099869105b50e061c082da87db009c13082a70d3e183c24a9819075a150439e867b103e208c1f690868e7b12bc2a0802704c20eb44d284590d3e17ec099873588761a468e280ae8a83009c13083b302f20eb42a09019103d150601384af0a8119465ca83688a8309841d689a50d3e17ec2a081330b93347c2268b5a8b2739942358f808a832d1c23ec43b089a2d2c4018b8c889b202c3f38b4888772d145bb87f516f90db61b68229045e009c130869f03b207ac1498afd0ce24fcc24c83fd07621b0cbbd8be7021607321dacb9502650ec61fe83ad07a21dc41b9438186fe2e3c3f48b8c86ff20143f98b9286f32ddc5bc865115f10dce1fe8bfc86db5c44013433588da1794738431da54e2fca0afc0270306057a14cc2a305322bba16dcfdf16f5070658c8aed0ca22c5a0afc15f004e0b94130869518f1057e33893f3004e0b9413095db0766057c38d80e682bf009c13082e507660ec41e2831c82bb3d747f48c1d1f7d056625b804d14ea5122096cc7b18d20d7c63a4027a2be009a084c60f303219c42af84a102b252d207cc09300d221bc80240e7854e00b2072d4f7132900b602280f92b724fb466f840503ea00948e84027804e183c01698190ce24fcc084812d01ca28fc0738aa70316276438d81bf054e384c159971882b314f42ec41339a163c62073c02d0212039433881c3025a009c022982f0e36039c1c9854103ea00ac0af40e7821204b4338802d01ca0114c17871b02b228fc9f9802726de12648d58109025a19c401680e5008a60bc38d815926de12648d380e7147e070c9f9802703ea03dc01283b502ee2dfc0df8aad2406439cc1d8133155e353421d413396362c241b58b0a81cf04240968671005a0394022982f0e36056451f81c302d6009c307981901ce1a541c98541037e04ca0acc0df054d039e096936f093200b4022982f021203943388a3f27e6009c8d381bf1c2646ac013802d0ce203940968045305e042451f81c302d64fcc07b828709ee4c641da87d301cd039609681090ce24fcc013860f0c2200b4c0c867d01ca2a9c0b0818b249e404c0e08159176207a416d815d05922ab43bb87c7167e1cd419a8aaf06da1fe44038b4e86db2d2c59e836517190cd619a876885b700b4013815901ca05847fe860f05da0becbaa8bb105b50da678c92191a150b6e0348671089a0aa20acc1c1004e00b40728161303219c49f98aa70c1e04240c5924f202604b454f815902ba384c16d82b3a0aa239a0e0d819004e183c33893f3005a03945538109031605849279013025a140440f87c703e20b240e041f18cf6298a0e0c67127e6207c3e392632969039609681090ce24fcc013860f005a6064022982f03820b8407280df03e20acc34a80c116fe0da44b7897506c225821b4c02d025a60bc33893f33032009c307869501823ff48d39013207e01ac953847d07a6439a159c0df01ca0b8433893f3004e4dbc24c8ffd254e0f4c0e641f183d219c49f986111daa0dbc30e8ffd254e28a42258b0f15ea0a8c5ad41c1825a00b4022982f0ce24fcc013860f3032070434a80c116fe2f4c01381c10d2a04b40168045305e042430798190ce23b541109013207e3f2c40781f0844325d44b082a5132107c6c0c80270c1e19c434a804502d600b481f8fc701cd070609681090ce2070454f817716fd0706096936f093257fc0168045305e042401386710a0207045bf936f093257fc0228671017a05647098b98838305ac33893f3004e00b4c0f80e709ee172402291a701ee04ac5e5415f808a19c49f9860f30321a54809903f1f96203c1da80f6825b04240b5867127e6009c307802d303219f40ee81ef03e21a6434b84370182062c5bf812d038606fc51f8e13026605d4956855f02be28fc9f98035234e01ac143908d150d05d64b7896b06d62662099c1330942157c07384f701ee057e011880f0ede2382099d469005203dc27b8a4101cd04b63389819004e183c9f9867d086e1a640608b7f0d2e07bc10086713032009c30793f30cfa10dc34c80c10212062c34b81f103de07940b5802d1dd63b5430e92ad0abe039c27b8fbd101e1dbc40f8ef50dde2d2c8418b8c821319c49f980270c1e00b40848133154e058409689d90e3628fc153815f0d2a00dc544901317a23f2c0fa91a7102652d401286c309d613bc4e381c10ab9057e0848133004e183c09689d90ce200b4553871b054e4fccc0c815f02ea) (q (ReplayFast.packedGroup 6 0x81c839839b0962091433e83110e2e1be43d485130fba5bfc2d48329254e128418c801f0412037408781cc863308046a58af9165e2df45a28b7b063222aa194c75705c61cfa188c671040e0e6cc0c8873304200640158bcf03f60bb49658d65039905d6013867109621a820aec0271a261624c0c86710cfa183c0ae834d07360c4412e81e503de1a5c21b8b7f10e6608419481751322256c4b589991dd60c6439186ef063d0c460139839069a0574307831120ca0e9c393840a874f606417b832b10e627d4c1043118622009a1a6c15d0c1e009c68998190ce219f41a6825d03ca07bc34b8437130e2dfc439982102ea187476a434d82ba0d34013830b3032183c1808873304200ac00c82f906222f3c512927c869b0d341cdc67127e50d360ae80270cfa10dcc1c860f1a26606443998210052008400c802b20e653fc4b0896f12ea0d846a543118c1e12c4c0c8671052650cc57e8797229221cca5a82a5946e00a4931415d804e344c25898190f5e358c15283ef07f205740c380e72dda4a542a9831114290a960138d63030e1ebc130860f1a2612c4c0c942d054a0c2c1a688732b4e52d2152c1870f5e12c44be85af10e60c44afd844f0aa60a160dd81cc82632d145bc880716ed009e8af80268213010490040d3854a3b9203ec13100fa52e4812409192c225d44ad80e505423b92016c8fd005a20044038b90805b2d343fc8b4e804f009c130867101221a84013802d01a6024455381090c1e0984c0c86710e361a8c2af839d006e2f1a084c02704c202442fb80d3005a2a9cc0c8108844315f464741098c1e19c42af886d04423b92048c027021202440698aa7005a42c424a85b504c2606402d869f0f561e641c687150a7a30142ec911f0bae0694189895905ba0fe4202939708ae1af41cd8ee5074e0a1477286ed1e310e9e5a68cb316310e6e1cd8b77171620245a5439b8736202c4028b4c87370e6c5bc4109804e034c553802d2162125408487d70fa652d429e8c050bb2069418983f9004e00b40698aa702121f5c85887d3296a14f460284950bb2069418982dd277e1a541309780850b2ae4598853116d5042624a86712ac22bac361932b14d9034e013802d0ce24fcc1498afd3032034c80b9245286652d430781090a7a15f42af83d30bae00a401084f5050a0ff40d297bf2131034e013802d05262bf424a867127e60984c0c80d30d3e57743d587990e2a14f460285d9223e45fa069c67127e60984c0c860f0d2a034c677955d069e0b22069c49527e6034cab08aeb0bae0f4ca4095a481a70ff43eb87d307620d6c38a81e9075e14f406985d881df00ec01e8e2a81cf337c227831c818331743f487fb18bd00b627780c1004e098407785f70ce22a9c01686a50f320e7444b80e703ed00b601384ef154e030413080ef0bee6064338860f17f600b43cc8037073a225c9f98a3f0e3607d4ab086bf0e2a239c01585a5200a13ac9a3855c82bb57ec1fc988281cf0ccc16d402d89de009c13080ef0bee03043078bfb0c2217ec553815d0ce20fbc1fc83a7005a106c16d80e706d22f6c1d5808281cf0b94073402d8052260c4a883ab05ca00b21d3c0c1004e0fe41f784ef04c203bc2fb860f17f618442fd8aa70ce205ac0c18369130e30042ac841b01060b6c0af91c5142e088c1d3455990b22662277c0c107fa009a072c125139a0392060c0ef004e098433886a1004e098407780c10bee0de630882a3968e17ec099415d804e0984c0c8671012a4ab44c385830b0a2a9c92794b522750306013826101de19c435080c1004e098407785f70ce2057443692ad30d20a8c5c295a30e690a8e13086710546295c17c95a311cd0a8e569936d0d7a289414a815f06f10576077802704c24dba085cb5f16aa200c5a140c181de49142fd802704c217dc95b836905262bf433893f301de49140139017296a03044ea92ad09d613bc27982610bee61a4a19810b02ba02bcbb891a326d905768e289d52ee24db48d68f61089635ca085c4590ab10306c0c867127e60a4c57e80ef248a183c0609433006e1de42fd8027202e52d413085f70ba64adc1e08a5729ee0cf47bc8ab303ea14d40e48265187e0094015845102d64f34956845902661594085815d1d923c4475a93e71d3d042e8e286e91a6a2e8c60c8ccb164a34ca077c02704c219c408587990d2a1e94077839d112e07dcab086c306660adc11b40ef804e098408587ab0d2a1e941c682a326da468c07743a79cda39fc73e8cd51ca10e6e403864319ed0e361e0875b03ed0a8e013810b0f5619c49f9879930320e6c55387150d2a125413082a305b607dc92d9123074e14d422896d509e90a8e013810b0f5619c49f9879930320e6c55387152ac21e9434a84af04c219f44ac8a2d080a0e3429a91f10aba116427b8ad305450e36bb88b47071a04ca151cee50cde3a1437682a311aa22c4a4f8f02873719c408586c327e6009c3d28695095e0a4caee827f15fa295c600839a8757346c6a683ec8737098433e8ad30cde04cc5ec838d96ee190c5bc436d833a058a19ac5e11e4d0b6e5128de7046e406c10586c68547134c25b8f2682bf164c2f185e71f2d042e0af84950932009c13098190ce24fcc34f860f06da0b3416e81e903be07cc085838d073628fc9538035066a0ff4151889717f61c2c4dd82da8533) (ReplayFast.packedGroup 6 0x1ab20e8d11b03f653b40e882a882770acc0f1867101ca097405f869d147e239c40a93f3093203e4020813b04560754b2d9025022e1582159c0f920d6016c01380e504ba09840f18671017e1a7477493f309324ff407c804130f6239c15982c90f8e19ec0a188230a961d543ac8ff5078e08045d880bb233a037c0dd81c8878f5bcc96642c980b6009c072825d04c2078c33880bf0d3a3ba49f98499048a03e402082b3059208cc0ea81e12cb63fd480a8f9d0316222c58f42c980824f7c100821397620cc409a93e083bb0c1c1e583c71be902fe0f180e501f2079405f804107ea101c0a18bff237d04ee42e840707ea01047fa888c817f039434c81dd0c1e182407c804103c6009c338899b017e024c02e8a7d200a30ac01a876f249e13cc2c340bf8276078c4cd80e503ba03e40208261004e016c109867b1046207c2a587590f9e1f1c7fa94b507a213cc16480bf1246222c10c43d18b2e13d2109c13b00b6009c07281e31336098477481e503de03e4020867d21ee022c10080d507a23fd209dc1e3133603940f280f9008261ec10940f981ca098412e81e3004e016c3388593144a078438d813b1dd20cec07c881a8b2719c42c9869d095e009c2ac4593804e0c5c072825d00b618442418af521be3b622acc31709060b2e5ab97d315e903e682a820081cb078c01386710d3e4dbc9f988e901ca03e4165855909320d343e394b50c1e1c0c20383b71fea276405f8ffc8ab30b2c0f1869f26de126433893f3004e23a41a687c7296a03e40728703076e164c41143b7a9720eda165c1e30d3e4dbc24c867127e6009c474834d0f8e52d407c84ef08020b2a277c04104660764571965a859703e402081e30ce24fcc34f802726de0d343e388e9093260e402d87030426359c0ef82dd1fea00d4164821902d648e210ccf091e0a3c1c74e8c271d8d084e22c81430ab2208a07cc0e5004e078c34f834d0ce24abc02d83170906086407c88150e360eac9528c8881f30864013869f069a0b2c0f48219004e078c34f8671255e120c18b93f326de0d343e394b5093219f4109905501f1084e338869f004e0b2c0f98bb10ba602fc360821313a50b2e013805b20aa0b2a10cc1e30802009c0f1869f0ce223a46bf81e3004e039434f8671255e120c18b936f069a1f1c24c85a50d3e07cc33893f3255e009c02d85d30d82274c10c82130592416427782951f19174e35e8c728b4b009c34f867111d2359a2c9cbb1066202fc7fa8ffc81cb19c49f9868301c915663ac93e08a6307a454f40e5804e078c34f936f069a14c482a805b0ce24abc18b840909064fcc3e394b5093257fc1658ee903d2077c0f980e5057a0cc45d8977b0a12045c92e453180b6009c33881e3255e4dbc4a7840927e61a7c1a687c7296a23a424c95ff1b060ec484c81df03e60b7413d977b17ce030cbea8f0509df3c2471a8e9d1d8e056477b44499f1a17947c841e383c6016c0138f0f1db21bac1948b76877b352c1f083bd1a0e26943f48d08880b11242028c2c89d73c3c1ec8ee920fe3c1a225d11b27d9112664c8c7d0fd6325a21bcf071d6605bc76344059846329a1eccd4d1e090eae1d58ee8828f1a9c0a39270877b0f843ea43b793a60e9a1d5c2531db10e9e33882a8873728ec362436f89e205721a6c6711855056e0e681cf02b6062a194cf090bca3c1218fc5432dd10c662a8922a81ab2d7c5968b6116861d7c3f580d4862f11647d4872086230f645af42cb875a2a7c774420796be2d745ad87f91fba1bb477241e38ce24fcc34192b7004e0974338869f185623a4307805b0e42120c4d281e3040e0ff410481e9082a18f410b82be854b070c2b04209a39a3ba2103c7210906039416281e9075a3ba20f1cbfb29ee0b120aec1170a85039654f8d2f03d230ec15e8217082903761e08bfb153d009e8af8026812325d44cc837712d5009e013867d01ba0d14049815d01220bdc1808303058e2bf46b782cb046e0a1c6ca40918122009c06e834502ba00844d4802b003200a4c0c867101ca56844188aad077a183c1228175a3065b8c2054091804e0374258878f02ba024401380dd068a05d40728021135200a468998190ce20ef4556835322b9024601380dd068a05740ba80e509621624338867d06ba098410385f7012105d617b830315fa08dc30e40e5804e03741a28021135200a4c0c87a901c9057601380dd068a00844d4802909626064149924528662bf430780e58f2e0ef2048c091133225d407281e912d61c8c18b831e81bb009c258867102ba081c122924501ba05d417b8301081506f651f88e682eb009c338839b096260640ba87a90f2e452443982a50e2905d6013815d096219fa06ec0270962057492280dd144a0c0418481751a2619c4103839b048a606433e8d1506221bf437c87a90a260d64b7f96110b52031c25081e31762007c57981bd041203e4224844b06320f54194879d167e1eec31a43299dea352c9c24319972a26fa104c36f168e1e743dd8b3e83c7057401384b1248a344c338820701ba0c0451283110f525bfc37c83590a261c5c122867d0e7e0c6444983d70399037633e843701b903e659b8b4316be0edc5ae40dd82ba05d401384b1248a0914689867101ba07846f381e303aa355c07c984f03760b6c07381cd26da44f4b3b40dd804e05740ba8d130ce2))) (q (ReplayFast.packedGroup 6 0x4c4544831709062ad433886090c1e1a542af8a53149e282c31b89df0e322932071c67d00b6009c0428081026207440ef804101c6081c122c22b0666091413098512c160f2c18f86c4848b19c41ba839d147e102a103c0e300b6009c33e8085010204c40e881df03c7010454482a504c227f462889650c521c244d141df951219f4042831709062d740ee8b570c9629241998de7144a406ca2241dd8906039438c8c1e83a30eec12e81310cfa016c0138085010219c424181d1040e28fc15b973483a304c433e805b004e021404081dd26da074438c82b70d890746013867d00b60214040813109060974544841504f60afa098c1310cfa016c01380850102074425781df012636041a2892883bf074492081d10cfa016c013808501024adc33889290e121d9462b88e683a304c433e805b004e021404081d103be0d120e8c131048a4a340e840c38286030a0e8c245059219f402d8027010a020433881d10456078c13082a9063f29a437d87090f69078e0f1824503a204c4338935127e6016c013867d010a5d8ca8f90f92cb5074633e805b004e021404081e30592091402082a51e1e0494130867112920742122c1e30cfa016c0138085048a020216dc2ff061e08da122c483062e09142ac42c983c6009c12e82c9046254440fb82d907823142164c02703c60974241805b040e19f404281310ce24fcc11485f52f7e4d444174207938a07da098c131256e081c0f1867d00b6009c0428081220a28b4512936d15a63c3a098c1e3059212c4922867d00b6009c04280810f5e081c7748f0f02620c7c22441319e1e28b409842c980b6009c16482db04c23c3c7748ed9063f1bac1f08b4a85b70b2433e805b004e0214040820706563c3c16d83ab063e28b418b8483144a322c63d936d0fe2323216dc32b05b60c7e33e805b004e021483542db8cfa016c013808501020b2410386711bce28949b682db0672009c241867d00b6021404087ab145a19c435f8a69123e1c3c18f439782d60862195c2c9040e078c33e805b004e02140408671065601041158375072e1cdc3da87090eca18a435f4397840e016c013867d010a02040f1832b145a1e645dc8f0f02862b4c0e2d0b703890dd633881fd05b20aa2195ca2d062e0bbe2418ab48593009c103823109060c5c0f1867d00b602140408245945a2ad2103c245040d0ace02083c114ae4ac419e8086848b078c9158fa90aa21062103c1e30cfa016c01380850ce2091410393f30e06120c9ef4207848a081c0f1802700b6156415282611e1e3ba476c86eb07c20dd468042a5808219c4350925b224612644d594ed0551091610381e30cfa016c013808501021d241e08a570e5607dc88d92b105fa0bec17c8959067a1a6c9b68f0f1432091480287031f96120c3da85770b42422a122c027050e1b14a7680410ab1081e0f18671256e09740fb93f3078206620f1c67d00b6009c04280810ce21a54304860f01c6157c0efca191e1d066601382bd0d0609ec2418414825b0eac0968ee881c7016c013867d010a020433888e901c504eeb0c8ef681c719c4071411989de52d207cc671200a164461540e596b62d7431b8b5881c74db46154085858e3812040c0270ce2020404280e30f9a28fc61593fd01f2429c47340e38ce2038c08c869c81c7038c040928d023250cc07180850102009c02d867101ca3c3c73b860f0c12009c3388125017f08ac38c8a6703321b1c3eb80be8233038c040928d023212640718041010a009c07c8671147e1a7cab682612c16074208cc49901c602140408027069a1a643a587d70fa652d408c813b251a0eda09dc4ef0082077c1958397237d0466013834d0e961a0c07140f984ba1a7a071c0e3286602047ff8027062e021402d867101f21a9413081190276120c92098091e1e062c44582ee82772d7c5aa8b5d0ff63c3a08cc9fd17f6253419b86fb14ba60ca07cc027062e021402d86110c1e120c5fd820681c7021401380f901c6009c2578483010a02043388a3f02321a7c12e826108160cdc9ef41198ce24fcc013849518561f4ca5a810b8a663dfa071c027010a038c07cc6710e36097415b822924ce1a7a071c027095e120c18b808500b619c451f80e30d3e097413088e7129a081a071c0810ce24fcc01384af090612c418b808500b6183c6158bfb0fa6081ca5a96a10a660ff415293bf2dd50216040981f0109030ebb181cc817f030c38a4085810a020494680bf0d3e09743388085004e016c78780e304560aa4314802d0df61d6a071c05b004e19c405f869d0d3e097478780850932010407c81d0817f0214040928d010a0204013867127e630ac47487d3296a038c04086090c1e009c02d867102161a6405f855e82170214013867127e6016c34183b71e1e03e61e0802c81cb0204013805b0ce212946d4822081c70794277849926dd030e119822b2cb65d8c7fa90250a7e030c08c40bf824a3c3a042c081004e19c433e8085090612bc9158611248260247ff86a50aa209840b0818b1116500c5378ae0810b009c18b805b02163c3a040c0f920d619c40f180bf0d3a0acc51f93f30932091407c804101ca0984013813b01c60754b2d8081010a00d48049015017625020e8d2b103a1038e338825d0d3a28fc473881527e612640208261080e050c7fa81d103b6191c1b7855d01c6) (q (ReplayFast.packedGroup 6 0xb749cf8291254e115c27891a683b30064130869f048e0b241f7828b07f24a9cb5d86a30932183c30495ff05b2076480581eb1ec2115c22984f10a9a1c543bb8391069e00a40e342d980325aec130869f0c1e2fec165c29907023b92164c247056f098434f860f0c12184400c82b7060e0be43138a2305160b2473d8a24859317ec1549225075a07cc900802d06d10ade130869f0c1e182430885fb00321f7c14582a920161d6c73d854085530a64772815f0875091e130869f0c1e18441fe94b7048e0a961fe869f0bf60be451182a5057a07a41d88650854b0be418483fd21261942123c2610d46126434f860f0c1218442fd8019022e091c84c411783b208bc80597bf03d6045cae042478fbe0a449cf82fb00da114c511845907690916122837f17161fbc5c7424596fa2de43f68b7684335ab45bf420984b2135a103c4bf25fd080e00d836e83f715fc12341e38af20e0a0eec74f093507562348d2481bf0c0c06f41d1896a364a0e0c4b10f1d06ee23f8416833318245724175898a42420b0c4b12291057619082f282b719f47e8413d84aa1bca09dca8d247d04c63a39036825b11ac6054119881a477207cc7e317e9037e1868894817f364c7eb84c51e89021614e8b2081032ec402dd439302a202c3f98b508057222c0c597c8805340240dd402782323ba200cc67d00b6009c042867101020064014802b102602fc02486110d7e3d64c0482d90e36597205fc0bf0cfa016c01380850ce24fcc3818027003219f402d8085010200ac409867118562a2401480f8817f016c01380190cfa02140408029005619c440981bc805704b4338802b27e619f402d8027010a1c0a015c05b004e19f4042808100321e9477481311042415409680192e5202fc119867d00b6009c042813110421f3c7fa8671005608ac02080810f4a4094317813b03c2214432780df06c504ee00c9729025a19f402d8027010a02fc09888210f9e596c0158029045601041ba81d520120732098c0bf025a08ac02080290cfa016c0138085010200643388749102204c404990d300ba4c6435f965b05b240244e341318cfa016c0138085010200643d2812d017e3d64408822b0ce200a43c88131253a312489488e70a9662b42c0813b1dd23c1476c8d491d8d04c602d80270cfa021400c80810f4a00a4015812d017e08ac1d5881100821e8c0988f091e0e056c1ba815d027a5e5c09e877902c213dc1cb80f482c3063c782415d83aa1d240208143039a073c0b090092995056e33881e103ae1a8424c88e718ae0f4c387815d181904c6013805b025a3d6409d412d8cfa016c01380850102006401480bf01d20c5c338802b0f4a1e8c177922b1f5260240b0855302b649aa074ca251bce204419d8e4f2036082c36240bf817e00ac20c40bf805619f402d8027010a020400c87a50ce21d2440880bf008204b486995610d7e0b6431481fb01d22ec2096c02b017e010433e805b004e02140408019102219c401487a5054a1a6c7ac812d1ffe4a74ab086bf04ca312416c854b0a9e151c0fd9043011a2ec402580f302d60eac7748f050262234c74e8ef7289e3b62098d027284a5c14797412d80b6009c00c802b0cfa021404087a5017e01043a489e100464ac45d8813d011e11642a880f302d6016c013867d010a020400c87a318fe086208cc1711d8d038e88d80df176102fe013802b062e156418c82ca805719c401380190cfa016c04280810d2e184401487910f4a02fc0f4802b0126434c9f988ad02320c5c241812c8057009c05f8719003219f402d8085010200a401580e304560e9a071c611062e077205fc027003219f402d8085010200a43d2802b0d2e0eac0e0402b8ce2204461540298032102400c867104ba00a49f9924509324d4495b867d00b6009c04280810f4a02fc3e6964f0d7e0b64a88848300565dccbdf40bf80320974014867d00b6009c04280810f4a1e8c05f82312a220b6410140bf804e4adc18b84830ce219f402d8027010a020400c87a50f2244a412e87a3161e2cdc5a18b5506c23bbc77585e11f5500ae0fb925b22464f7c5f594ed17dd00a600c80270ce225cc12e94b70032009c01487192e1a07a495b8483062e19f402d8085010209743d282088053016c01392b70906097433e8085010219c415e885d04fe066438e8c2a803319f402d8027010a020400c84af245600a404990051f96168449440298032490402d8027003204c433e808501024adc494865b0e121d944fe862907350066013867d00b602140408019017e024c1a280e30262253c544867120d603e200cc67d00b6009c0428081017e1ebc258813103a20d1400c802b005249140ba4029868a00a433e805b004e021404087970ce218249f98d6883bf0c5c46c41d18cfa016c0138085010202fc09884b103a249143cb88970ce206f20e8c67d00b6009c0428081017e1e5c0988897069902fe05f81df251a19f402d8027010a020405f809303be081c0e841df8cfa016c0138085017e41ac013867d00b6021404080bf01c60746098894f151219c407cc4830e364f7a071c69501f102fe098867d00b6009c042808101c6077c0e88041017e09140f180bf808219c4304860f0d2e30ac10393f30fa600ac500839d017e07d2103c6710c12183c34a855e83bf0eec0e8c0e30cfa016c01380850102) (ReplayFast.packedGroup 6 0x4ea4793411783aa09741fe94b7168e00ac00c80dd1e32045c1008167043a3cb4a5388d311ae091c41d8079023627ec78180ef27e23aa20b3d3510f3244340fb925b072a2ee40b383ed28c508063698f2c822f1e6401b85fb04ba0ff4a5b8f2d0da6529c46988d71076091c14b818305ca5f3c08b95df04010a5e78180ef2b19091e7448e7327b63a3a100c2bd03ea0f348ff41f3951209120eac02b03aa0776544801903b3284412241d584ba00640158a1101ba2b4a08bc2e52f9e4fb407a979706b613b418594b4820f04e461f40dd945a5ecc52b40d39fda178c7f940918c4e02164d495b708ad0156796805504da2c8a02ac6db1e5900b6892802d13ee0212016cb4b05362c8a015c02b0962034c00c802d0c2248ac177850b0a3a1a7c34e928304ba1db414b81f2805b00ac25880d3003200b4b5d8055012207ac14b80d50b5256641c040d58962127c2bc8577296a1a72048c0d3005a01544fe80192d7600ac0ec809122be41941c08ee5083212c4ac88ef500325aec304860f03de488c31e80d514de21cc15286ed1c3d03562d485af0a8a0752048c9fd0032563c258869f2bfe1a8c30492230cea16a40ee845700c641941654055805612c412e86a30cea57fc34f860900aa16a46ea8a3680ab006412e802d0d3e183c5fd8246805b00b40f580dd01a600b4048802b22be3bd400c8b4700aa03540f781e10831035625880190cfa080497380d52b2229bc8399677134216ba02ac4b10cfa1a7c5b786a3054e015206ec02d03d6006417983c101a600b477a802b096219f40838b47022e080406a869d2d5a154424f85b0805b00b4048802b0962034c00c8749051603749a587490962182430781e50d2621cc09284a481bb006417984b10d3e1a8c30782a701b9045e258860f144656441644091805612c4069801904ba52dc34f95ff16de1a8c30886090c1e19d404883170906172408b42a78cea0d54b56813386162aea048c02b0962097435186750d3e183c304801916de57fc54080d301222e5408bcef52dfe56442d496ad146e2a7c17f82ec81231d241e0875b1faa0a9c51b92628057034c01580910266045c00c96bb048a07aa08bc019066e0f0420583c509d6045c02c8edb054a1b543758ff8854b2cf45c6836b166104ce00c80912d7600ac12e869f0c1e2fec099407d846201f48df4133826607aa0efc0591e1d04ce00c825d0d3e532430881df046204ca0efc31709060c42048c02b01a6024415284eb005a077a152c25d05490aa636886eb1f310a961e08019054a4b9c16c81ea854b080408bceeb00b23ba2048c02b01a60a9434f860f003253dc51182fb05f25fcc00c869f0c1e288c17c87df05f653dc1e0828f03d602442028c6b1da90376a7b80dd1dea3b546a584048057457c00c80d30056076408b825d20ca1064069802b00325aec0ec811704ba41944fe922302660de20eac1bf137d04ce3a88a16822f0064069802b03b21a7c2fd8611022e04cc10e82a91bbe387c70181d51ae90aa6b5d824482670bfc185840b061e006414882be822f1a7c304802b01a60064099906515020fc408b41338032034c01581d92d7604cc4fe958f059504ce015840307e24a9c34f86090c2217ec00c80d303b25aec15f939f08a61164122813283b30f045fd86fb0c1e1a7c12e810713fa419431392b103b100ae01587490e9607ca015d15f005504268989073012a1292083c1090eb611e437d900b299900ae154825d01a600ac0f08107143e00b478c8c3d056e2e32083c01904ba28943ef867d05de041a015c2a901a600ac20c825d003219f4177810705e71f7c3ec82f90df2288a083c3c105b2041a177c3191f51041e1e08ef504022d1c06a8557039a073c083835285b310ec048c44d077a057a015c2a904ba006414580d30d321a4c30481ef0056287c016809104023b9489282d9060e189c3a842d9a2621292015c2a903de183c30885fb04ba034c00c8a23067a0bf417c87df059226c4015836885930cf457d402b8056073408381ce856f2d2c1bb8b3085530adc34f860f01a61404154875b03d200b456c42a98d3e034c15b85010c1e0064164802d01ba4b9c15442c9856e0064772828b05310aa651182a905f6338215bc69f0c1e18243088019150252dc162822f0eb6045c18482b7172a424c16042b785461a7a0ecc4570a96114a069c1d901a636a402c8db081a7098434f860901a64df40c3856f1781034e0ec81eb01a6098434f860f17f60064123d6bb0701034e13081d90d3e183c00c80d30eb607a41d692e7048d034e13081d90d3e183c06982f914460a9601681ea81a7076400c87df01a6091e5ca81eb9e1e077e02c8f1881a709840f580d300821a7c3078a2329de009444640d38d3e0064a64860f0c221c8424181df16be2d6c0698b4317f60392069c80101a507ae130869f0032532430786110bf60ff4a5b872109060a943ef81eb0eb60ed20f5c63d07fa4264b898a2283b30984aff81d903d609844d480630e960c3c1858019048e0b6c14782d90551091e3a5874907fa07ce5ca8dd483b30984aff81d903d712c453b41d984c21a7c307860900320764251928303d60a2c12383f907de4a9c0f982d8848f07ac15b41f3a01638847b041eb83b219d4130869f0c1e4a0c25186090c2200641fe94b7054a045c1b9909903e6)))) (q (q (ReplayFast.packedGroup 6 0x484c142840d052a3bac14bc4830e4234c491296bb142234ba14ac4c326263c44132866b0ace1d4a142d2131f6a4fe4736424582ce01cc06a87bf026601a4142815f048a3e52142c0690f7e1f8c00c95f90fbe2e3a125cd091dd641cc6758ad306be0cc466942458ace19ac48c41678da20352039c0d50fc600642f286d700e6059ca878244848f01a436b85e509861efc46d88d30d6e246c466861722aa115c24785ca848b09b465741f380b23bda0f5c4792791059ebec80d482830d4c709407380e6035436b85e50f7e04cc3f1801903d6130c9098e330cd610342339807266a38e42b895cf1c5901ce0a080d50dae1f8c00c80731dae00ec2348cc511aa22c4a4f842509ee17ec0b38edd09625f643b68a110d39059e36b8cc511aa23b476a94ad2f463ab4a3d8b7080e7035436b85e50f7e1f8c00c825d00e604cc06a86d70bca1efc3f1801902ce00ec2348cc511aa22c421285fb0d3e284469f41678bca130c7738efb08da4fe44cb8ef729163b120a0c0d5026600640b386d70cfa0b1c3df87e3028207ae717805d171e610c3ef416780e2035436b867d058e059c76b803b08d2331446a88b1084a17ec1ab8edd295a24f4756416782661f8c00c83fd2626059ca8787492bf60c5c241820082cb1f7ca8781a7200501ce258807282831f8c909931302ce543c3a695fb2b3e35b206ac1d502ca04cc00c80d51e021bbc25b85e505261f8c77983e103d638fc02e814119f226f420541eb9de6517402c88db1e1a2204034825325860ab20eec4592dcd035633e82c70032077425887af030e374406a41dd803204cc0b286ef1e023c7c0ee8e3f2dce050c22c8cc511aa22c491691591d79077625b803b08d222d40ecd3a10bf613fc49e8ebc82cb05940eac0191e2d059e989827d04f2520490e4165826605940b380191e023b8c20684b10266025c00c944304ba00ec2348c4111aa234c45884250bf61a84ae7865f2bc63b420b3c0191e023b8c04b944308d200ec25b85e51e3e3bcc3c08c8509ee13fc4cb8ebd28f63b420b2c1652be200646f781870f5e12c457e80d581aa16ba0b2c1330032059477180970032119c62088d51162510c78f803b245a109475e85fb1279059657e80191f12484ca4093ef09060c5c1f24147996a5aec654413382661f8c6d6802a82671f8c08bc67d058e00aa083c8812d25039615c94b0812302cc51340858ada59aa039cb6f1a7d00b691592af0ece47ea015c02b005a01048b681ea80ab2e2c5c38631170100ae00c802b005a076402a8a2d05650156020869729ee051c52b4037987a0aa2016c037005601543d7802d030a355c09c8b2a805b00ac02a87af006e00641458a1100e61a5c0488ee51e323bd43768085005a078451288ad2871024600c8a1103e61ebc2588ad3145a295c1e0911b05fa0be419e824b050901ce3d780731dca2abc14c8b17160e419414f8b0c80e71ea43d78073071a2b4c506906503ed01ce3d7813303e62b4c51683c1052a2f4c76a405b95822b0c1b38abe80ab00dc015807304c21a5c00c828b142201540428ad30e5628b41e087b5005a1dac02d8ed480e701cc01b8019051600ac02a8019142207cc5698a2d14ae0f0414a82f9020e3b54040c8ad17a501ce01b8019005601cc13086970516284402a8081010b2a24832841881032b4c3958a2d0f6a00b43b580811da901ce01b8019051600ac508807324560bbc95782451dca0a6416d920c80e700dc00c802b142201cc2fd8085048a01561458ee500aa3c62042c72b071901ce1458a11012201cc5448245010902461458f1905522c8c4b48f1680e70a2c039808580aa3b92039c28b14222b4c61e8a2d14ae2c8c57f8295028a2884bf18ab901de564c0398e6280fb05e40b2403784ba00ac00c811709621e5c3d787a92482024401b838d0d4219cc03e840307e25d3c5a382971baa402c0728483254e021203ec25d09621a8433987a9071a49043d78797003252dc0ea8dd520164a0416b8483146e14d4042802326b500de0158037022e4904048879704ba00640b38a8900fa2d1c6ea81dd183e55d407241dda96a18242418a37249614d40e1855c82cf00ac08b81330f5e49040488ef504ba059c0f48bd282cf0974162409180560774048407d87e208c403e97a9057d037607793a0812300ac08b87a90f5e1e5c258825d003252dc06e81670d4219cc0ea8229045e402c16b84830122008c00b9397037221420eac2bd03ee496cbd6891510a1059e00c825d01ba1ebc50880370c1204cc1238eeb03aa0af40f4848519f6059a0eac01901ba2844bd68cfb03a9091e0998609006e006412e80dd0dd2091c15e822f03a904ce3d7879720ea04cc4564247803209743748609006e03743d792492f5a0752100ccf51a5a1fc469841d58f521ebc00c8a11090a5dc46a581672b8e214428a83e9179d059e5b988690645045e12e80190056284408b8fa924560bbc95787670ce647ec1fe94b702ce3c6400c802b1422045c7d4922b05de097495787670ce647ec1fe94b702ce01642388f0e82cf5dc4905847107b201640698d7127f2385208bc11703aa00ac0b382471e32059c54484030726097400c8201052e61445918b1704762cf214bc1f718a21cdcbe3424784ba00dc5008701054601f61f8840300f9059e12e8019296e2d1c78c8f2d1e06) (q (ReplayFast.packedGroup 6 0xbbc12482550dce52c446d882b11022354550804100e212dc23c81432402087415886e70c06119c2b9968d173e057432e408d84560bbc373824900aa3beca5888d305e6023474d42f38dce3beca5888d3119a23542f084b710ea159c8e3801325e6099423c82b684570bbc37382490456032c1798e391d4211a464d42f38bc22dda115c2ef049201541158efa846708cc99842ef80aa092477c80cb0dc20b5e301840d1e22159c74f84c525f903a6b2d920080ab0b5c074805505db016478542d7aae20b5a16dc4711a390b5e16b805505b31bb45bb42d780aa03a412485e11e390b2e02c86e70cca62cc9648f468593001c96442b9844611b4aa04233a00e171c97a41d391aa001c8e3419f80b23cf2074c24900aa067c07497f5220201647838f631d3903a60748935083a074cc59944a83a712dc9ea86e70ace074a074c043240208cc88086e7096e17847908255126a1074a2591011b6a010c900821d01d23c7c330889904e20034155932310fa16ec46340e9828611fc8c8806322024e4422880e70a6a0fd43e780e914c643c4131876719420f4c2e08c10833f01540cf82490dce0164787804925a23c842b384711c8212dc2368a5124410adea3396d721990ab6971913e854b09541318c948497060c84d419f849201540cf8049054a12b4a9a84cd0a22092ca1b84590bf60ab46f6851e855b1b9c25b805909a6235446d8aa110be220471a8eb31dd23b1c11182590ae205b488a82b106ca1a3a154d11d26c90a9e3c2817324f50a9602c8f0704571b9c25b85e10ace078ea5881d394f255320cfc04925a211c43738b5b16ee17842368e388223061c200803124c2508202acf150dc20152046c5670cca5894006975c80ab023402a819f02223bac6d68f191e0a38dc28f8eb5007236c46d68259095a012428881e328b250ec2fd85770b521de43478de31211067eab880548223092c78c4055811a015471b847104aa088c58b8b5b15fe07945c086330c922e1c5c5820f1c9d03a68518a6280ab09240468111033e3c147758f110f0a088c12c8dad1e32074c78b8b17171a2bfc87a81e501d229a402a41d3aa462a649c0419f811a38da088c63f1c6e3c442b382231e0a3ad425e8bed0072014420782a700ed0236370808c80631e9c018408d828611fc021808d0a2e14648c882ad00c648041528711045608cc30581d32ace126424a8451063a5bcc088807d04c60bb40fe407d833e0d2c03e42a584aa010c156920100c611fc0a1808d0a0e145c1549567211242849e6820f00c6114429d8233054a3c62154c43908fe464428c8507008601c420e842d03d2079463789e91912475423782a9118a55d449897512a26151c64e42ad84925fd48808e9f1e0a015c156408d9ca611fc02197f52202092412a8143162e0794046804b055b3c44b128e9e854b113c38a82a506390a9e8e38838854b42343e58820840700bc10142499dbe3c4c12482a5054e3f3c1568e8a854f0a9c152cf231e261b9c12482a4856717ecbda42499e460924153c2a71e2509267898f2300861b9c159829f2402087458a866504d60aac124832e85675fd475142ad819600ec7338f4e8493002c124887c8553466c031873908a218b4031854902223d8423942a79dfa34a414b42a580b23c2471d82a388e254fa14fc0591e110a6e290850d20190a6633b89f2852f3bf40658ea2852b0a2c657424b8f4e5012069d2f500e7212c56e4037921a43fa016c0d300321f8c016803704961efc03987e31391092e00c82451e2d00b601680d3a482006a016c0190fc6092c508959b00321f8c1258a11048a006c069825d0fc610ec1fe802c849709744aa801a80e71f8c03942458dd217945bb41679d7a3c7c0b78ed0828f00ec23495928283119c68e4133abf6383208ac76d0fb21dbc25240d580d21efc25b85e511a6091c35b88cd04ca185c86685d108ad01ce69f96bb14220bcc9c2401b80e63c4c00d84b100e604cc00c80d511665c240a08edf2fc63bf475c86ef022a4d3c27b93e2828312c483b40d5803601cc099801901aa051c3778140828f01cc76f801900e6006c79286d71dfa04cc06a8eef0cfa0b1c9098e3b1d9a0d0c23481471e123bbc76683430906186c6938cdb20b65e6a0a3c7e327de4e2470984032a1e0d4c6758cd70fee338a0a0ceef1d9a0d0c02c8b3d02823c2206ad5f12fc63bf479286d701aa38ec02c81eb1e11035601d84692b2617ec1ab401b80e63c4c099814700e6006477e8f1b1e4a006c77780d51dbe04549ae94ad11aa3ae443a89e506822d4a08ac19d08d242f471d40d580323c9436b85e72fc61034909948b022a19aca5693350caa3ae200dc0191e4a1b5c78d85e72fc605e406a8565249a0db475c801b295a11642348a5f1c75051e0398f1300e6006478d8ecd2fc63bf479285e70ada1b5c06ac40d0cd6119c99a4073848a0a5406a81670db201cc3df87e300325c240a34245852e103406a816700e63b242b88244828f3bac1f0829304da051ca87824a852f01cc77c429582ce01cc06a8f111df20a162b3840d0489092e68489fd052609b4b628cb4848b1b64261875c82cf01cc76d82450962059c57e807301aa1efc09987e30032484caf890771dd60a5c3f1806927de4e24afc84032a1e092a122c0731db609140b3807301aa1efc09987e30032) (ReplayFast.packedGroup 6 0x3c6402d828b028616d4038836706ba100478a8e9f1e2e1b3c1388caf19522e742f5832111fe4e744cf901e86cf016c056928d0516098c78a8b671e2d016e056928d20c6016c78c8dad0f9a3c44b71896d11cd0ba68628fbb037e169cc0f405b815a418c977928d1e321f3402d84012cda1d546d6828711ce25cc1e9911f15d6152c8558e9f1e0a2e245234287893e5a6c885405b815a3c648cc8287019216240c58287015a3c64831928d0f9a0d9c33c867700b6125c021847f086236b4905405ba51a1f341b3849f2d3619e425191990432098c77580c90b12086c83184b3127e101c174910b0eaa2064428805a86cf239c0de83d314790d863ac966c85d33bac06485890dfe385c6fb85250f726332143ceb50b1202b414381bb807e4bbc0a1847f23b214645558435092e0ba40dd897314450a1e05696a120c6050c9468f190f9a0a1c2008183147a1e2414a81ab06b7442c4734287815a3c642599341007e050c2da807102263bac131828706b6095c56b4287a0c6050c94683611aa60a1c18182fb041646fa1b0d03921e606fc251893e86b72f0c5cb885b0bd50ba601f833106760e8a14ac2e9136507ae1a18f7083bf178463841dd8ada159c7b741418bc2159c22d91e482430164786411789763d42056c08d1eb204840568479011a0504b738116828311e4b738e1d0055048605684790286023400c867d02420b1c0a08ed71dbe517c2338d1d0bc23b7425887a306ce287484295912d123b5475685fb03ba3b0474b803d09ee064c059816d18ca109a0a0c67d02420b1c23c81430032050425887a306ce287484295912d12077427b81df1e023bf47588e9b152e554476241df80325f8c2fd84670842419c46b95068283048400c81eb02823bec7808efd1d361bb414a414188f2077c36d916f2fc6050478d8df11d71050636d847908ce05042f0835b1d410a562f0829486b709c465541df9e4a3c7c2f0814083bb1e8c2588479232216a42b184a10aee1d54a6685f11fa9048676d806300323c4c77c8f170986103436a812108021e94195881f1e221ef42b3866b25161892090cf1708f23bac09084b10f462874ac896891d6a3b2474f80b302da553a090c1eb1e223bac78b86d51d3e09c40209201043a094c9ed9890815b04840ef80ac824302b40f9808d015a04843d284010032207c912814306ce4fec1b081792c3201647598f071e125b64763412183e6048400c867d058e42142fd84b10f465644b7f840d2c32077402c8f091d663ba476380b324bd077675e8ef31e4a3b4401e857102da10944579023221104860959619024201647848eb31dd229ec7834121ac32103400c88a3028601c406480591e1236a47838f0d1b4e368c2f0856706b61bb40138ba3266a337409086670cd213f427c8854815b023478c8143003202b40ee836789622c1420081870af25c3cbd041dd9df23b6c7758019114658641b340ad815a07741b484011df258647888ec91fc63ad21b4cef91dd658647888ec901b63ad20eec01903ba10040bc87a5103e48941b0c261075d077677c801906c2077476d8eeb0032228c1b3cf171e0a1b5479841e988ba4baa078d6191e2e3c1474f8f1125d63ad2056cdb1007e050c00c80f106ce024c895805d1f9a02b4b6081cc815b0fd40df91130159043e425940681e300fc0a18789038e073cc4083f51fea46fcb2d803f021e597c94780f10a1207a4941864e86cf3be41b0ce9f2c323b6c78b92ed1e090d6e8178c7e811b01540468ee086af095c521434d8b8a45f2197d17d115d092636f953e827b060cb48408d849204f404680551dca044476e85e10dbe2dda195d421279a00c2095c0591db1023602a8249011a04ac76d8ed706470164ab88ed886371d3422a412b9db62bf425b8ed500b2364476e8ed91dae159c3c285e10dbe135493d88d502d62dc40b988ed1d5a166402384f7233a04ac4d8890725c5057623293a2811b023402a8249027a032c74b84b70dbe119ca5284d30002234c0ae90270635057602c8ed91b2259d44f38eac827b015476d408d80aa092476d86df081a3b7433292c880ab015409e8eff027a023402a815d02223c0a0aec13d00aa0c8c09e815c8647633c37390e081a715c40c980d2827b0c8c974813d06460cac197433d8076220a197d8851c790cae09e832322be0bb2191c13d049212dc8d2431f80b23a7218ec00124850c6651e9515060227cc1e9413d827a3c52188c6032ebe414a16cc6e105610a96b0c8fda80df0c14181806f1f9904f609e824901960c4426286e10c06414c13582038e822414005967e827b3c6409e80cb1d3d04f610186e1008204f2101c0cb1d3e1b8402a808d0082092410182a528421e9c200867b17123472101c14300e216242f688fb106a080c7828b891d6a180c01e8425115e409c45d83e325f5080e064818503725bfc28a812111be080c2ae8ba1102216f45d3429584e20a52046c08d1e3a0c6412485e105b1050637681408633023478a4317844619849eb82c900ed0c4662a8e44861f4ef4477922c85e71034039c073236d0bbe22e8d4684571b8411542cb8ace5a1a115cb8d21ea374cb3e408d85de023402a81f305de092404680cb081a016478385e10595057602a8ef8811b0234065822b05de057475080410dce04f6900821d0c0604f20aec22b011a))) (q (q (ReplayFast.packedGroup 6 0x2db20e9c46d09763bfc28186df043a134c0e994c485af522ca869388854b2bf471982a51e020b5c1438e9a85af016477b948127dd0a9675880591dee534c74d84c900323bfc1fe803908da0f9c36f94c504ca087484c4287a2e623745b6422b84b23c52106d4c90c5653b4106830d23f107ae0b68b630ae207aa109c49529f10756425977c837712d479a419f801e3b1208bc4b7022d05962f38334820f016478340f18ada3b3202dd08d1039014e30d845d1e71010e02d8043245e014a02dc0530086016c977801a810f0884809405380863d64029812b0086016c00d80531f023e34021928d00323e644b48f3700ae1304c31809c80a7010c7ac80430032016c00d808701e24a3402c8e9d00b21bbcad087e30976048477b840d020e369c6d18ee900a63b1a083c17b034258840e5890106a22eaa078c05b0086006c9468e9f00b6010c00d80872b423bac1f081d50db23c1480e81071091021e021801900b6006c94680870dde01641458b2304d609b47a540878086016c00d928d1d3e010c02d801b251a006404380f11df1021e021805b003600649a08f111e0a3c5c764901d0ada37a2021c08723ee010a074c5e70bca3fea021c0e900860bb2074cf150087021c88080e9010e010c0b2916d0255059676d80e982ca016c043804322da03a43be819e81d3021cc62805b0dca1f8c5c68a2d0dca2e3412a847f028603a20b2c05b010e1f8c0a1847f318a0594516825501d1059602d86e52e7a3c42074c7e30ac6145c3d88765090a52a456940cf9266432424794d7099d023e25d84b71d45021e0478087019e010402c916d1f25033e0438ed7011e61040438e9709760164b3a8f431db1030e3018956810f0104043808f00b245b478540878186023c02d80410286368437787e3019e3a6ca38805d251a25dcb4480871e02416c0b28ef70c36353a067c0591dee4bbc6038efc8187457cc20808f2c32016464d8e9c815f17949ea408f811e3b6a056d48f232d023e047849d1d3d023e78a80ad25de025c02d86e5011e36b46d88ef91e26103426280af01863b242b880cf0ef25bb428280e91e2e09c4330875281d3061c23c92ef00c611449c88cdf063214ec1ba40cfa5de3c4c764857100b61b9454a40c3830e36c46d6857b2f7a52fc02080e8815f3c4c2628ef9081a1b94788877d0ace2a52047c0c300b61b9405692ef0fc63bac12c877f1df23ad478980af011e3b24059819302da43a4432890d2ce5023e23c814300b61f8c0bd8b292282023a057c7b7015e34f2061d16f015b3c5412a81bb1d6a02b40618f050982016c77c8213007a033c3bc96ed09ee061c887849704563be2067c1871d6a1b940a180cf0392063497d927f1085084e3728f110efa0954788840d1d6a050c1098ec90ada2a52109c1a102f2033c0e440c38376016c37280ad02861f8c775838b07c209643bf90d11b5a36c477c8eb5081a00f410982871d9205b404782a5018606fc1999851171a102ca8c96e31e2e09c4b158c15029a3292152cbe106662ca2143c143034205ec0e3421388b20a1a0ddc0ad028606eca2080ad2682016c3728ec91df23c44782856d081a1df42608a9483774d0401f805b0dca1f8c77583e104b21dfc0dd98172f4e5bfc6ab90b10e6e1ecc3b28be5218606ac5028ad3190207842a582128377016c3f18113037502b60568f14819f0a941d08a0d17362f140678c6e854b2e9464f8c03019e0e6466842878c065d32115cf051712108c97688af24f23c5a056c0ad1df23ad401e82a4815b02b402d87e31e2200fc0a192f6815b016c78a86e5012e02b20ddcad1171a060c3db40ad8b123c5477c82d71e25016e02d80ad0456016c02c81bb050e02b20ddc0ad00b606ec33e82c706ee11fc25780430866181ca8b81432322482c3e487911032207c3ac83f51fea48f21bbc0ad25de016c0dd801900b23c3436d8ef7015a4a3459c83771d6658649f184f709fe4ad4783437780b602b40dd928d268201647638ef7081a006478686db1d3a368c6d38b3928d6014c77441bb86ee016c056837900b606ec05680590dce4a34977819f1b463a7478784bb06fa3c34330827105160954c5989f90e86162c7d3437da51a4bbc74e91991d8e15b412a866504d6472400591ba8377016c0568379015a4bbc02d81bb251a01647598ef7135a3a720ddc1bb06ef02b402d8059050f4bbc76c41bb837618fc143437587f20fbc189428780b60a1c11580ac850f016c0dd80ad050e0164977941f1e0d0a1e056805b00b20ddc0dd80ad026a060c20081c90356016c02c878926824bbc14a8ec71dee0a1c2b6840d2c3258a4786428788025ca494687cd050e239a0ddc05b015a06ec115c05925de3c3a0ddc1bb00b60164056822b278234aa0ddc05b045602b40dd8e1700b204d401f92ef08fe476429c8aab1c1612543ac94f92cb64f820ddc05b00b208ac056837500b209643c2928d25de06ec6d18e9d0e863c32115c22b015a016c2da86ed026a03240388ab919e62dda115c0ad00b608ac02c8374845702b402d822b06f301641bbd2ef1e1508ae02d87850b1202b4977805904563bda1bad2ef1dd10dce22894cf17510dbe20784c12c810db63018c1c80b73b6c056805b1eb24a349778e9f1e0a006478b8b8925d90dae1be868a86d306841b3c1790395016e76d80ad251a) (ReplayFast.packedGroup 6 0x2bf471480b51c7a1b3403d8e3b0d52077205ac6d300f604ec71d407b897252c4469902704ee2994967406b889e034200fc085016a01ac03d8afd003e0b6c23894670a4e49b430b953d0d5216249c48265042604a412385e11e45091e709818d291612e41234213a712522c049939f0d72084a16dc51927de051416f42a580d2024ca338457273e41bc35c870f31521294063842b0069091e7918ecf11f23aea094d6db123604a2109d8a924d50346257860d01a104261aa87730211007e03480930d52162418a93ef291657e49c4840320e60994238926d008e222c0c59881003e3bd4777824716d1011e23880470a32415c21a401f958a2b0c17e836306be0d945608ad505c6007c12e8c330f7107f682b84568253236c5b6406b80d601ec09486cd09720a1c74c878518c60d5c4858e95209632ec7518a6102d605cc84a8e9280d704a4035807a83bb11c48408537239e113c00b806d2446189c2198709092a29042eb81ab0fb65c949a3909c80d711c436686610d520a1c6be846d0092096c0ee8ea9054a3a8c84091cf299e01b4035922303fa07e4649821308650a962f08a4b300d07762f38d1c81af1b4c06b4129825201ea09dc4af08e204ea094c4710da63ea406bcea509725384c46407b95fa04a4152807b01ae4d4c231840f0d9a1984c038eef2a462a6463140d79dd211b406b93531e11035e366881726c901ee0948afd054a1b3433080d700f503c67d8952281af4d4c231840f300e37044d382c901e101ee57e8129054a1b3433084b908da36a49a982c91e1207742f09365266a23544768aa100f6217c09784110022104c0038ec70bc2369c6d183fd06ba162412d863f1d6610dc8f9918f0b3a63041a083470ef20eb448882d5114e28cc9c180d685930ff40ce97df31aa4d1cafc80232abd0a9615282c926a6118c207866b0da6601c6e08a088593118c07e85e129790a9623693530da63c249b288d30bc229e496742838b02573482a932a825301641438e9c81a34a0c09440b5810a034457e80b5054a0b2418a93ef1e4a12dc709818d29163b4414183571d7a3bcc09b97a4859352bc786866508c6103c36f9806854b048418a8f251c260634a4593ef045e3ca4768919305060b8475e42838bc212dc47c852721f5074e25b85e12b0902d657e94d322ea4cbc0ce828308da074c7848dc11d9a12d405a835704b63bba0e9c6df22ea0674a6984b70bc2159c9b288d511a623b455081d304b60a942e1981d1dd10a966318ec283a745d40ce80a929a64ca40e98da91b12197cafe40cf8f0a033a141d175033a4604032932f272a534c26480191e163b3c6e48f23096a118c05a97bf0bc2096c8d08ef1132e3caa068c08505ce034402480591e1a0a0c02684bb08e211b436f84d311a6409c04d818d05923c9484091cf054a2902164c28300b20b2478642a580da488c549428380b23c34c378f288277113c09d42459dea0914777423b847a11c422740d18992006411d80d11e461784264801900b23c2c02684bb15fa11b4aa288d511a6235c47690271076509404d944904e606340ca8ecf04ca371c6e1847106fa3bc41528f2b081233c498b828320e10a963c08f83054a3aea164c47109761b7c2368350854b46bc2b2940f30ea241a068cafd01a1039e07387950f42182c8cd924f241614d4a4340d180b212ec23686df09a6234c06882a51e1217842b38a7922f90a96204846d0dbe134c46a8aa108e20b6c5318a510bc21de433282a50d0e3eb477785fb01ce3b32068c46d09761b7c26988d3204e2354476805906fe3c247879449318243943328ec705920c344db80d11d650dfe0b2846d09761b7c26988d3204e235455088ed08e20dfc1c1877d0cca0e021c1cf2728923b4a1c0c6870bf63d5427b818f01e216621bfc4710976013423686df09a6234c813809b031a132400c858906fa1edc36f846d097619941528eef1dea601c3be8a5486fb11c4227817901ce182c309924f083e1bd4c0740e788e20124aee843301ce125403e423b8992006402c8afd04763c2c6e4823c86a71bd4062919b06a508ee57e823a86a7096c2c0807d182e557211dc4bb009a1b7c23684d311a6409c04d818d11aa217c55083e704ca016481c96c3047a3c3c3be8665054a1a2c774823b07fa18fc7598039231e26dc763811b2e010b9e1a98084803b060cb02825b05ca5f3c3b587b10dfa1bec291801d05cd0d4e1a98ea709920064752435386a63a9a1bcc25b2d790dde3bc877d1c310d4e02c8afd1d3a35f4238846d0dbe08f40478ea306a3134c2b388d512f6471a11ec47119be14dc8e7911f0c3e4d1c11e952c861b01646d484bb07860a9477442d78ada12e4335988d1086217c463801129b5074e05a8281281903f6a91920f2bd102160e98afd010a38cc07e8e9b009a0b5c1868f0085af12ec16b8ee681fb016477b83511e0212e477393ef2916384c20182e11d8a0d4c07e8bd31486097477f435180b2534c77b40cf88da1b7c067433580d626c2042c1d315fa38cc77380851d3612ec16b8319850e3c02186c4bb06190b5e26480191dfe0a9623688a4810b3b9c758817300b23bdc2c494d329164d4c780818b1d8a5f8c4a9808483a70a9402c825b099238cc77b960507fa060cbe7876b1cd60b5c7628e9b0ada12ec02681d300323c04186c27726e2)) (q (ReplayFast.packedGroup 6 0x372c23480eb14ea1ba48bd94251e5a0634132840906320af4458821d084a4fc42fd883b26a2235c52095451e4903ae0268dcf08d2134c19e80eb11aa29d4192821f116245eca12814b01fe263a0e8c01d059201640e88e9c8593007c00e82c908d2103419182872d923a8a191c4b9081a32ec1918e95266e562a191c5370972035c369825d007611a4ac993a1067a03ac2fd84f7043a046c0fb91230aba1cc422b838d0eb241bcbcf9034863f06348da4319809a20e442193f12f1e5092164c1d11d41093e0c6811b284d074602684b904ee313200fc01d15fa074400f803b08d2103402c8f071e1a36a425c86cd0f8a4e8476384ff05923db4759401f967200ec2348059003e3c320e8c01d03a25ac418a97e2847b0c54a458f1b2dca3b2a0e8c01d16725ac200fc6cd2801007600e801f1dad01ae0358372803f0074191801e813f061c8a2401f803a007c76e401d803a38cc00e809f01a1058623098aa829b19acbb0409f803a007c023d5711c71002e13b86cd0cc212eca9d937311aa234c0058875204e4f5c127814d013d0076023801f15fa007477d81610992006477f866d29a64cbc7628ef70e423bf42b8840f096a1b7c33293350bca07b47814161803e011c00e80591dee3a6c25d84c900323bfc6d08efb08da1b7c26988d3204e45ec0c6915d1dfa512476289e702f63ac401c8ff1136d007657e801d02c2534c26480192302005c05484ad0a2251644e99151093e19e49a685a9030e1ccc0f687b282c32bf426480191e3a534c8ba932f1e0e067478d840f096a118c76586df0ae2199499a85e503da3c8200ecafd02c2132400c82ed003a08f40e8831f2a6a144402c8f091d8e512481388d306323acc0598e7502da3ba4a108f0f08da310218ccf7d08b2554a11ec5110992006417684ad257e45143bc8187063e12ec02c8ee90cca095c23686df2a02134a0b0cafd2ae20072083ceaf2c663afa00ec1071d4211c402684bb099200642368f1d0dbe134c46990270136063433288d515420f9c1328db91b6636dc11e801d1e363adca24819500723b2ca62837d1dda095c345877f1e424c5c2048cf4803b36e478e816107fa0f0c00e8ecb207226120b0c6651dda095c34587790efe3c845888f1b28923b2c8d78787093e1dd48944047803e2bf4023831902c10d56258835486330c6477d4355812615d45ba84a50ce614dc51b92b517690c667808da10da60d5477f84b106323bf41b28ef727f20d8a1b2cda1014a3b142b893ef2712384c201814504ca063483e848d0cd63ac477380b30686055c432891b22aa0d8ea728f028633024c2ba92bd06310d5636984b91b42198418c8efd014a3b142b895371dee4fbc7098403028a41f40e7848d152e2eb477394a1068625c218cc31513863bdc3de820682c3011c058c3191d3501ee28a8a1d030a5bfc6ab88df02724d3411a83c10aba058492584472d3d011e00f807b008e0d54920812115fa0d54256851d0a3e4d4c2889535099a50dc22c860b01623c2c6e48ebb1e463b3c33595230c361b4c207805110e600e42b880b3117a230c8c490d7002a05ac11c824110f102c628884cd08b2132457e93530cc21b3405883632a4603f410388bd0b724c2a1b1c6611b82286ca9140b1895a1444a1b860b099a54d457e93530a3e14746d48f091d663b1c43993590ae2435c482816b030e408c88480b086ab3c1c78f87291b722824a9188c11236118c78e80fd0cc2615c10382652b6a3c6c2dc89a6808f011c03d424789724002023c0690126522c9c4804908e2011c1b9407b80f60c7c02c82871e1901ee123807a82eb0684b10407b803e2bf403d810702ea0c7c02c8f0d1b523c2433086cd0a2254d4763944910860d46550935882eb041c02c92411e1501ee00f807b2ae211c408b8ea11e3e3c6c02686610d9a05d479087bf316105d636686610fc61024236804d1b6636dc269937311a6409ca959449032a3b2cc478eb70072531498b8a2b02ea33c218dc74f06350d1e3698ea6861b1b4cbf0407bb0de55c478e401f803e01ec7174283aaba0a0a173c57d05c70124a1d919b0a8a10ca03dc01f00f604aa16fc8db1236296a03dc07b003e3b5a16dc1770a1d0a9e77180d51dbd0a962c4842f1d590a8e20090a3075d08ee673944884272aa45088aa280f7007c03d41e38b6a3a5c7608ee1289208ec3a2407b8426078c03d424795fa04ea0f1c5670bc212dc2da84c900323b840f1823b89921b8c0464213b0de3e8c151407b95fa04ec76f401f803e01ec06841d39c6238b41ab8e3c82530f4c01440d180b238d2042c6d3128a118494c407b810a007c03d94d315fa021400f807b0b120c549f7948b2712384c17e818d01a20b6c1528527025239647468f571cc104a618a948b1c2606342c493ef01a20b6c9c482fd054a149c25c812904260994238926d0c2e5b6c48b88f503a638ea109ce8b1cbe3d2472b41298b120c5410989b481a3522c201858901a2062c92a40d1a712011e238804724d901ee03d80d103ba2bf403d812901a238fc7148e3d047604ec71d423b95fa12ec2b394b111a6409c8be800d2486026c716818d06f904a609480d103bb1b7c71e412981a204a409dc23b03b904a67188129311e38f471d8e2d0f0a05c493d41299c6238f471d82a71c55034626480191c7d02d602592aa80f7) (ReplayFast.packedGroup 6 0x4f3428285132c6e3f543849834812312c43d19591081a508411a8ed502d63b7c76080911d5906de00f84c9003204b4052801d08d22bf40af81959dca1b5c153978c82bf0614afd809309621e8ca7196fb093e0bac14d85f1246504b62648019003e3b8c0528059003e00740968ed909723a5c02681d0825b007c05280590992270c76c81118032608c1ea8289042e232a06bc03b08d251240598193108639d4bd89426814b007c00e84690992029477280d702be3b7476f812d019621ac0f18e97031e622c27f8110825b007c772801d083a132400d40fd899212ec25b849281af007c052801d007611a476e8ee50bce016476c853719763b042cd8ead027230f45d18d352b86040427b82f10aba0f0466540a5803a007c07e80a5099200642348edd1dc60b3c76f40c38032608c52088cb092a085c09640a5814a03f400f81a900b2132400c8ed900d214dcc1185dd08ae1f4484b40a581fa007c00e80d708025f0c74b8469014a05e406140d781ae3a5c76a84691dba3b7c2f085670476622c85c8ec10223063416d8eac81af016476c846901ae3a5c76a8edd1976132400c8ee305ae3b0207ec01f003a13240658ee100765c8474b40d788020da4be180c39dba3b047f18eac814b072c12781ce80f71e8cc0086a32bfe2ffc2d485f30add007e03d801f003a2bf406184c90032035c09084c900324d4c206841d01ae228c234848302220c342588a1d014a03f4b84907681fb045402880fd2a4a179445e8ed30ae24c2a08ac4c91e1e0ca4763866b064d02962648019061a00ec234840d1e4e3ae47848dc1036e08fc335805101fa186c05287ef04ba230446191891d9a20ac0598657105a08e46454111899200643d184090222208c40f9225032a2ec408a41b79e1219ac3698206832b0614b7d8555267904de13e9392822b0164c1e8ee881af132400c935308d204dc18680d72fc600ec0a393a109ee17ec26480192fc60c3426988d30962024c08a840d29164fbc201897d04ba08bc0fb8bb115a63c9c79692a31da504de26480692bf600649f795f9047904b691186b90d39030e03d801f003a2bf4061813705da04dc2068195096e06dc112866d03da413c09688af0bca59647694225881a3744332904f014a22bcaf08ed0836f06dc05297fd1b5106de33097fd081a5b4c763419580763c246e097fd1e4a19942968a8a826f04dc06b80692bf61034ae794d327de57e4709824705f6100c9a3818d039e05ac7918ebb1d9e3ca43358f7a82c71034934958a82b3061cafd931e826f035c03495fb081a573ca6993ef2bf2384cbf182fb08064d1c0c681cf091a05ac09b8ebd0cca3b447bd8f24826f00ec2348661026e0564bfc8ec282b31034b694137aff23bba06bc51500d257ec9f795f9030a04dc17d918a81874d7c03dc0c3003e007457e80d71d4635f46bd8d77011e00ec234840d09920b24752801909623a9c1a394e51d5231043df85e511aa234c07e88b1119a3a74211842500f613dc2ff8e93269e3a542b889dd26f6173c27d88e50a5d049e2b893b481af030c047801f003a00ec23484c915fa035c00c84b1050e3c946e8815929ca3b441869717269d035e061808f003a00ec06b94a505d9035e00e801f018600ec04780d7036e0134234840d15fa0d946e48dc31e46371c0ac8a751d9e45eca12857b02f65c0c2b48273031a065c0ca82651d76058cb10802306563cac62086e911aa0cf40a393a1024e08942ff84fb104d0cae3f1832b20aa61f4361944722150d9600e80c3059106dea528f2881af5f0406b40c38186007c00e803b08d213240db8ea5003212c459c80591d3a0d1c9d084f7256a51d48ae8a35257d04963ed97bf024a2dd20dbc0c3003e00742648059050e06dc02684bb03a329d47f041b79e1a006417640c7adc6457429b81b7180a4d1a061c01f06ca007457e805903a235f47538e9d2dc6199436f8603209e4ddc06188b704a2095c4868e990d0e061c1fe87792c0216b4b028b11221e0b7475483c109324a9c40187fb1a06457465d85051ffa069406343738a7a1c54885905c86cb5f0400e4363917a4e8a192c74b08810c8e0c68a70863329d49728a4083a361c400e414b8c06051a00fc01d003e052c99781d129a60c62061c03b08d21b7c061431980b2132400c84691e1212dc2b3954511aa276c78541d18992006401d8f1d2d4e3c6a0a5c4c9003e006400e803b08d2052c0e882c91d4a3c8c0ac85e12a8a3b3ca3988d5023622c4211922d09ee5c7475d42c9811e5ac20e8c08f0992007c00c801d0076529478e414b80b2132400f8019003a00ec0a581d11d3a5c8417641d18992006401d846903a23a9425d804d197614dc53a8ecf22f606349968f2b0bce1ba44cb859b2b260cf4778972f1d750746b58848909760ddc82786df2929052e264801f0032007401d8ea12e423c72099c567134d03ae9ed8f08803f2bf400e80eb02960164234801f02663c34034831529164fbc70995f92fc63c94768818d0bc25fa411e8f2d1382265c779401f81d62bf400e801f0296074402c8469081a4d4c16496c91e110b2612e93ef080651fa11ec2fb05fa087e3ac922883a311a479480591e160c541678f2282973c7c02c8f07081a19ac11e88d32b1503fe6a9829081d7074400f801d1e3e3ca412e8b3900763a9c02680591e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9c2f784e50ec61e3203ec04f08d2007ca2d88db1236220436d84b9028e273c14988870149013e00f86db0972051c2fd8009009e03d412895ee809f01a4234801f28b6236c48d88d50db600ec25c93a109ee002420680fd04a619acb0e88c70c2e159422b89230a6e0912004c01f009e04ac027801f139e3a84234801f097200ec36d93a109fe13dca2d88d5139e0024027840d1d26572449c8e948013013c0048159003e273c438404f899200640278f1f0076045c02780db0012094423484c9003201f475e84ff2b86030c06e407d899201f2061d7e30bce06a479687a50185013e0b38469003e516c46a88b10076036c0048251027a3adc23486db007612e49d08db31b6e516c46b883b11b6246c0a388d3081a296c78d85ff229a432c08e811f009e277427d88270f8218920b3c469003e1b6c01d945b11aa22c406d800904a204f4234803b09724e8427f88db1236234c52d93db1d71036e06d800902b3007c264801904a63bca06dc0db003e00241298eec81b7007c004846928b6234c12980db27b63bba004c00901fa04b600f812b8076132400c8e671d4d002600480fd00d2007c26480191e3e1bb409597e303525b7429b80c3119617743d2872c8257132400c803b08d207640a341178dda007a004c0fd003e045c37680690526132400c8ef300124f2cbf140098992006401d846909a64e8446a88d709ee13fc42f883b1d7a04e4022919d1da2536c00490ca822f132400c8f1e81fb007c07ac46909721b6ca2d814711b6220448d80a481b711a4a2d88db123612e436d80690a6e263422b40a584da58c4b0e407d8032060c09c82e52d7a24f407a957505d5002e005801f01a100ae25d84b71c8d002e01580a5003e007457e800b00fa132400c948b1c52036c71c811702fd036e25d80fd036e38ea03ec46701b6522c0bc840d1abe2ce471f8e3d2a761b34b14825b11aa159445894bf00fa26c4bdf80ef1c560374ac9922d09ee17ecb9f8e3881b7119cb8480da822f15a407740db9c7238fc07e812a8017007423384c915fa007400f80a50056036c0058019025a0ff47168e290976045c71d8571032a179472087a703e2508208bc01f09922bf400e80a50056036c096800b003238a425d915d02fe07740c680012672134a005c467025a045c7168e291c7e002c71e4117830e1ebcad0825f13da119c08b8e2d02b2235446988b1204e5edc714831d1c750566ac584d11d1a1794748412d80d24e24c21827902b1036e052801f003a036ca698e3908ce132400c840d1c5a38a471e856d0976471c46a81dd09a5036e01580a5003e007457e812d1c5a38e459c80db1c7d04b618a95fb00d24fbcc21823d2f263a1423380ef025a03bc25c84d111aa22c4bba8424825b3a1c0b3812c82ff38a4b908e3c82eb4b4c7f340d78af605fc7d0402b814a007c00e8afd01ae05d40d2802b1c6238f412b86650ad203bc545402b896241dc2bd817b29c6132401541a5803e069471841d184ee4a420d2c17501ae029400f801d15fa119c7168e3b0ae212dc1a1840d034a38f412b86652942078c0dd41a59c7615c425b8d5f081a132400c8e3f0da619ac99a85e529ca39020bac0d703a206940bd81a102ea415457585dd269e56442a483930391074600f8e30834b00740d2801f03a1078e0c296ff1aae04e483e877905aa4cf41ed8e41070e1b8c45041d184ae38b41a186650cfa077454597952099069606b80a5003e2bf471e80d104ba132400c84b10aea42bca72947522ba14dc0d581a5146a5efc3ed910f0cea2dd40df86a5004207f415d41bb9c5a05b471541638cca45f4ac4414b84ae199401e8a8a81af035c00f801d1c72052c07e81631c76023c0dbc5e10ace119c0cad6cb1c79058e00e801f014a03f4718841d0992522c71e8e3b051a0c3c7b68e2a8297007c05280d715fa38e40a58e3b096e074a0a5d3531c5212ec0e940d7814a007c00e8afd08ce035a088d33b267a5ca416089d70395035e06b81111c7104b674697072fd5035e07e840d01ae38e471d84c900325b2471f40d78992006471c8e311c7e38b406b81710ada04b4a6c8e40825b04e420481cd0356069412e840926765ca4bdf412b859e38ea088ce3b099200641678e3e81fb016465d8e3481b715b40b140d79c7238c406d8e2a818f19947d240a5803e38ba048c1111385007e00e841d003e024405280fd0076529477040a5814a15d400f80d71dca132400e8091019600ec23480c709ee04b437193a109763a5a063c01d0992024400f80a50aea065485796e301ae3b940658afd025a1b8c095853728ea30145b580c716ca4d1c1e08ab9079e2cc2096c059083a13244d78f930976013418c412b8376052a06bc7e3003e1324048808d003a1324048801f0196029457e812b01ae257c2748575215e1f3486296e3025a1e7c1ad412d89d246643e6981f1032101c397910b0ba904ae00f80a5003a024457e812d0f3e1e4c0ca895f0f9a418c1b9812a832b007400f809101ad04b62ba85ad0b52126424b82e901af3b8cbe08ee08123007c09680a5003a0244264841d032a06dc25887a32b223b7c7568e9701ae3b020dbc4c9083a62fc0ca4091803e016476c801f099200640488ee2832b006c7724091803e132400c812d014a007423481b7032a01a4afd80930992006457e87a30122) (q (ReplayFast.packedGroup 6 0x22044668255206601dc3268459003d01de0058001003a1b9ca5888d510ea2a842b385e1096e0954332903321fe48848e9812f0bfa1dec009841125e624441328269128e43349c3832280ab001c71d8001003a0a4c005867d0992015471f4007800201640038ef7000e000400e800b00ee1cec74d4077800e0004236801d0446002c37382930cfa01dc03c80a51dfa12dc26988d7107629fc85a8265207a3b142b882b924410296c1188cb0d7a51d203cc007000211b400e8293001619f42648f0100f2015477e40798002007400586e7014901de003800108da00741118d9b1b3e002c37382930cfa3bec03b8efd096e52c42f0856711aa236c46988d710be2204466883b00f229fc85a82b104ca0ee419090cd207a063476285cd23e60404091885304ce221203bc00700023bec03b8f01003a088c00586e7052619f4c11826514fe0aac332887d154258d48e990ff1dce3c0c3bc935680ef025c003800108da007400586e7052619f42648077052e0296c1188cb04ca185cbb440918afe0b8a003c001003a001c048805900161cec74e400788da000400e809100b2002c37380071e1212dc26988d515420294b2a9156814b000400e846d00161b9c02c8091000e3c2425b84d311ae20ec78385e10ace09540528eb3222e432c0069220814b3c1c31f988f1dd2009c06740778ace11b4000801d00161b9c25b84d311ae20ec18b88d2800f000400e8059012211b4049800b0dce19f426480071e0e12b428885750b564e3432f807709a6061c1c540779b4a36a41a888d4800f000400e8059012236946d4846d0446002c37380071e1a09540fd81a9014a236c46b888110760aac13296dd0046012c032806700ee00e4759863f2d421464774813f2876249c1898aeb0f9e3c3a052c001003a016404880071e1a002c0d481fb1b4a36a423686e7099630a478790a705ce4cb2003c001003a016423682230016516c46a88d311ae2a8441d9381000e3ba476390bb1d66445c45490ca8123002c238824880ab015404640078972002c3308001003a15b47d693d7000e432a03ec34310f101ae00b96dc80ab12e437380d5015d002e02c8055001638d202ac05900aa002c785405580d6490402a406b89920064005812109920064005806b114601547d48459245613dc30884af0002007402c82c70db660247838da91e123acc906818f03be1de4a818ee880d7132400c805900163c3402a8fa908b248ac02484af09920064000801d00b2002c16386db301215146d48eb304462db401c94c511ae3a7441d8093300a432c5ba804b241608340cc4055801600040f9400b80aa002c71e4055801661bc0008e328017000400e800b00aa3a9425d86ed29c224ea02ad86f00a9002e02a8069001601ac000801d012201f4149847124da337c05282371c9e0ccc264808d08da080435e9058814b0154048806b00020074238807d08da088c61c400b80d6000400e809100aa55c42648293011a091c03e80e900161352035c05509920064163804908e2519c29a92b3095e01a4049806b08650246a9e805580023bfc000805509920064058405580023bfc00084c900323c0402a809108da000400e826d097201a477e8223294e236c06a888112363c0c15782ab2c3a18941ed82530c2e1ef4773926d08ae1e94b4240918972015403495bf05be134a02ac0010dda007200fc2ab04ca0ada005cf230dda0a4c2648f2901aa0152004c6df09a62354458840d22f1000600084670016326c00f40018012000471e401f80020024264800b0526032c71440098076007c73380088053061483e85150272011446f80f3038e42fc01783c90051002600f8009007611a47ed407d8526132437780548013000400f84c905264ba2000c0590002002471a40018992006400480011c7d013e129866b024d00062338009009e01f4ad08e3b00161b6c25c945b11a6409c0488e2904e2064494880011c5a2adc9d040918016516c004804f00fa568471d84b10db612e406a8e4128422c14b8484f70af2062406e407d88ce002c004807d1c52313c718407d88ce0024264800b0526013c0488e3b1c6212c436d945b11aa035443a8e410f4656445b18e2c809f002c36d80091c72013c0728e3a809f119c004840d1c72002ca2d88d5097222c49168e2b26824292004c01f0012013c02c803b08d2132400c840d1e1a12e436d93a109ee01f413a94212b420454784407d88d2132400c80591e1a516c46d891b110212e436d814705260eac052404f803e01640048f0708d2132400c8f0d097200ec36d93a109fe3acca2d88d5028e17ec469804f127a3ba2027c0eb1d6621d49a08b631d8d0026004804f02590026061807d0012007c26480192fc61ebc01d84690dda491a061d5fb001219f416384c900320d5203ed5fb001219f416384c9003201f41aa97e280fb013c26480191de6007c0048253022e57ec01d84690cfa0b1c20693a109a613dc46a88d300fa3af41aa8f2501863cb41118fe48187217c49182350aca15ec0b588c71da25c14121911480fb11a400f811709a6236c440804f09920064779825300fa4304796407d801219f4163815e809f00242c4801f052600ec23484c9003219f420684b90db6516c4e781472742235446d87251236013c03e835d0f5e0a2c6bb8d7b04da19ac312961d118e) (ReplayFast.packedGroup 6 0x348a11dc9db029d08ce12b877f2d7d07de15f81f70589075652398b9093e230c0ea85da845f19e45d9422daac20c4a115c5671df901de4678076844f1a346b542258b061614a5a9350843762ac77b42178e9e0b8a03bc4c700ed085622e966280131174004402d8b6a00b2085c57d0215037e17d80de841b07649b7420383b24012100d54b003107f626e801883ef005c10a41f582ee0ab20f9c35702cd07b60f68f0a83e328443ec876f0b5107b677483571d8d078e2c083532ab9077e4108c911045077642188bd293507662558018836f00ec2358c76834b1a346ce41958d9238f2015c02b0bb10006000822a8227000408941918002086a0c7c0011ee906260008c3082ff000468d416780023baa0b2c0011b5905860008daa82bf000478b4159800236ba0a7c0011e29052e0008e04828f000470d4143800238da0a0c0011d9104fe0008f18827b0004740412f80023e02096c0011e2104ae0008e10824f00047f4412380023c4a090c0011cfd047e0008e6c823b00047e0411780023ed208ac0011f7d04460008df6820f000472840ff80023ad207ec0011f8503d60008ff881e700046f240eb80023dca074c0011cb503960008f6681bb000478240db8002381a06ac0011d0503460008ef88193000476d40c7800236c2061c0011e9902960008e9e810b3c0c76b83e11dcd017e02b925680b315c40c991d7000202cc0a8815702da0d04ad88eea80ab00040b5817b1d9202cc0c991d7153900ae51a85d68013180cbf640018992000406e84c90002011c0048e970012000402c97531d39002eafd8da88013132400080dd0056132400480191dc6002c01584c900120064780846704ba00041188dd1008212ec99d80c7111a3cb478f80250bce1ba40fa8d991d7a0b8402f402b80560024000804104620974ba9888d267600940fa80a500aa0b8402f84bb1b5237542f3808480bf002433e82c70002436c02f82ba80ab0024000975304ba08c499d8fb308b2002c26480190082223405280550b12050c33e82c70192059438280db21b6030c9db91be81931b4c25d8d99010a3aca02ac00b1dee3c0c2f38054814b0024000823100825d4c4468fb308b2012c25d867d058e031c6dc8277014a3c1a063c009000208c412e8041111a448c01281f507d655bc8f740a5a1b653747f588c3031a341203dc4b100f50186204811080bf0004004867d058e00fc06840098056018412d8001046201040638009058e372429483fd1e7e3aec01e97532ade3c2c4468f1d125e008c010802500be3b3caaf94ef042101860048001005608c402084c9018e61041638dc91d4a12ecba981431f663c2c446802300c2017c86d80d51e3a032475d80a5276e3c8c2f080851fee3ca2052c041062604fc1708551014903260048f1d1de2031c06481730282036c79140d5800200241638dc9099208c40209753111a436c78580c708ce050cc208ea51de20fac0e781cd1d7605ac0bd818d007a3b3c0598343029e218483388bf084a108ca2885fb09ee149c9589123074a1572063c00109920374004800b000201647dc97531f0d02c60488409092a24fa047d05125e1002600084c901aa6104004808f234a00042648ac900861b7c07480e50002050c8b080231f661164020916d0462132406a98410012023c206800b0c0602c406384e71b2e03cc27b80eb084103ce00584c91b2e0004abd955902d603cc61b82a881e75a2c76540b18c0600040a1916100c200940108fb308b201048b6800b099200f405884251b2e419c294825b07fa53bc46b93651b722f9c7f540c78c06031c75b40eb916e243411340e981ca0004ab784c901aa610400480291f66116430180e90fc6331446a8aa11162591408340e9800255bc26480d5001601048b68d970296002c000804122da1324ab78d9701aa61040048029011e103475f914f02d605ecb458eaa81cb0024000804122da0a7a063c567018d0356264800101aa0376149804281ab00040058ed7008208c402c92011ded002626480010012010a058c603007a199412b8fd880ff0f54575400980b200041498ac9242601fc058822d25de116406a80091e0d036e000814305262b24005870521b63facc2d81ce81ab12d486c40d1826a354c8df40cf84de3822058c00125de02c2061c25b0462484c17d82f907ee5fca052c33f237d01fe00092ef014a5b8c2ba90af00161324000804305262b240209195046241ec446802321b601fcab780911fd64c040e78d970dbe06340b580b101861dfc12b8603019e1a3c01e89051d56408c828824c819f180cb4094188187052c75f40b1801607ca057c30913fd029600084c9008608c4020829315924a344468061014a119c0a180ff0586436c6be8da931563742052c00b1dee3a6c0b08f0081231024a8d401d95d6007203cc3fd1fa6060c09a81ab1286008c98e405589720212023d213008500ae26480430001007e13b86b48017000426480078692010a000c001000e002c719401d8bb617742be80908017002c00380d08017001c0058001003a1b9c00f8047005638a403c8e3900aa345203cc047000e007c71d8e29000200747b1800a80ef409c11940558bf609ac1019032808f001c6ad813a803f001c023953d00aa1aa40038e3b096e35646ae800b0002007437385e12962235446d88d31542))) (q (ReplayFast.packedGroup 6 0x25c09180c9029e050c026802904e5073e068840d007a073c11d8143009a050400c814f23d6048a11dc123028215c42628019007e45b406e823b00ae210c92142ad881a47aa0e7c123018e00f40e781430ad204b400c814f1cd6059c3c2840d0ace05dc2628019029e04e4022919d09ee19948e393451086178ca95831f027d073e0bb81391522073a152c099115d04663018118853f413c0a74275881a46a2136d04f1dc1077676e989f1e3904f676c989f1e15047e8278f1c81d33ebc09e409b81d2449a01ec201013600f477f40e9906e026614f80e9093e047a01ec1dd007a026c068810d013209b4a4c8ef684db099c76b4099813600f40ee810d1dae1b84111804d092a0262135c4651b1d026612a826b04ea0aac260887b1dee409c04c8a40821b367406890e309be3bec270849501223c0c3be86dd171a04343db426784461b84232826683bb026c0ee8efc847f08fc77d41dd83ba00f404d84c5009a3b5c11186e104e907760ee809b007a438c27094fd09be116424b825f9dee103c77d856727e60a4c57e84c5009a471c42188bd02ba525c30b8a290d821afc132827b01424d1c0c685bf039a0ff415a89811372303c64b41dd81360342072c23f1dad026e04d8ebb03ba039404d803d08d6438c78e922d115e22c445d84df04da0936a7e8f0a83bb026c75d80e5013600f401d8f2308d607741268ee083bb13142358dc51b9201348718f1d29fa137c2b3922d1e16125c457902711764c3c57386170d8228a4132827b268e02840c685bf038e05ac9d840e5829e026e07281dd013600f426f94fd09c23acc22c8157855a413a072c0ff0137026c0ee803d01ca16240ab84750a6e240c66f844f223e627c34692a7268e47c42ad85610de20cc49584157a09e22bc45d846b313e055c76c930f0a4e4efc76082a50ada57dc2fc818d265a21aa0abd04f115e22ec45b890d116211ac30184df092a1384136809105523c3a072d4fd209e22bc45d88b108d6438c26f826d1e0d026e0ee803d0136055c29b8cbb08d6627c12f80e50ada05bcafb836d031a1df49968ee484bf097c903814084bf180c91688b7121a16243be86dd04be1a3c0bf868082af00f40ee809b055e037204dc2b7025a32ec01d840d009a45740c6904f115e409c811814101662094026809b2816121c1208156856f01c439080dd025a15d4a4e96b2835f06bca8f42af88be48b445788bb261e149c260804d081a19949e942ad915e22c445d826c85334bec815929714264fc20eec1dd05323ae20eec299007a077411942a98cca097a119d89f1dbd077601e81dd04660a6478d82930d1a138426f94fd08b2125c784922d27e6130445b88af0c06243481388bb15ce185c3608a2904ca09ec9a38665280e097c0c691b31e4d0a66119803d03ba0a64153c567098a10341274299a09e22bc26f94fd01aa3c1a127c32f209d08ce09181dd007a1314206904f115e04b42b3917c83bb00f4c4f90e303ba1a3401e80c902460374235904f115e031c262840d0cca57840a0970302f60a6482788af098a103433295e1028222e441f9027007605ec262804d2a56027494b818d04ca046cb1091b518c10776871803d081a048c82788af11764c3c81384c1069a54aa06ac4970982103481388bb22fa2b9c98786170b8a5d2c360403d807a0354719413d920a097a06ac03d1c7a04f401e80d501de38d471582331c76093c71c84df09c2125c22c922d115e22c445d81dc853f527422c80e8849f43f422c97372af108ce8718e390cca0aa209ec03d028504863e686c32ac25dec1f98360823f116493c403d807a5ebc06840e989b2125424b80e8807b5ebc01e40e980ae130481388bb25f640ac0c68265088900f602180e901aa00f208cc665046500f60a780ff01ba04b401e84c10cca047c09196190c06109408c88b7115e050448688bb04be514409f852721a9047e06e9539115e586491640e9829e03fc06a803d01ba586411880570982180c21288af117610fc293840d0cca223c2b2902701d2048c4af85d9027e0634119940702ce0994bab40e98c06109445788bb0b66185c02b84c1087e103444790270b8a16dca0382650d8a0afc16182511fb21b7431d8637027e205462340d581aa047cbd781211c6638ac71e80e91c5d048608f97af054d047e06a81078086050a074c66504aa180c37091bc81ab0a7c06a84771c5638cc71e84750cca0aa471d853709b2125430191f5232e390412788b681ab0a7cba9813d023e041c33282a9024214dc3019197116e243412f80d5265a43540c6871f01d10aa62068faf115e476a14fc29f08ee0a9e8718e38853f5d4c0a1429b985623a420d41bd930206f214bc171051b09acb8242878dca023213fc6e1009a09fa133c25504cd09fe111827484f3005c0119041254d078e0d0829315fa078a01bc03711e109d612a94e684e7589409641dd83ba49dc2d9426784d6099a137cf091dd2003c763426d892e13040ee8247a4ee2b9a086d06307fa096c086824684d33b7476c8ec106de3b520eac7cd03a9099e155887d10f621fc43a9027107654a49f8425f8efa1b74343424f8efa1b74a46424d84462102124c40d23bd0916338824504c20832123c2c1058a09fcbdf4245985623a49b640d78952035a121c2591c6108fe71998a11df908f6370822304aa) (q (ReplayFast.packedGroup 6 0x50a04cc075277e149c0d085812166026465d85b50006623c0a4931502b2058407f80dd028600e404d845928a2230c41f884b0531026e0d085810bb61f4c9df8533216602640d78deb03c6466cbdf90552faa4e6c07193de80eb00640a780750086000ca9a8123025a0324c50814280eb01d400180dd013a102423882d114c61de40639535025a048c2b384c5311e03fc0248fb30286013405f81670322095c06b8013017628e404d8c63120a242c828904b274a167c1af84f71812281a05dc2570072159c05d40d7a2fa058c47585fb2f6a167a05dc7790176258c4bd86530c8a25740f28988819b4cf4abb9346817f102423880e714c502ee8e38163107246c204ec00300ea037409f86dd024654d409685e308e2199453c85e30efa159c26280e905664d1204dc9eb016101d600c814f013601d402b81232c4a032203ac09b0006048c2b3988f01fe058414984c1081e0d240a18039013a1f8c20480bb08b2471c02b84c11072210c45e93f100ea54ac0ae85b30202065c2df82050c7633e205dc09b0246159c001988f01fe0d240a180390982103c8e388432a5622f441c84c108ca40ec0ae85b3043a16fc320409d8006623c07f8349028600e42b384c1081e04fc3be809d0dba02c63329354813b04fc3be85e30ace015c260840f0cca471c8be88d1268a210c475902b318208e4066882c8137000ca9a812c81331604bc44087807209aa042c25905b101e601c80b30cca471c46488d1108620a4433809d04824452037c84b04e900f68b78142805f006408e4027af5e010a007c097098202fa001c00f007a011400180792f5e04e4831802708ea14dca968cdf239e07f4481911f0ac2146c42b83bf04f25c9419d9106804f000c03c9063001e00f405893412f5e505401781fd08b201bc043802700763b5c77b8ee7044613040ea8253010a4c82013d7af268202c40fe8459010e02647838ed91dd20eac763802704460a3456f409983fa1164255867120c602c4b508139013208bc0ea883727e2087404d94b504462bf204dc69d23f6268ca2b40879c5e38c471a8e2d1c7205c404c81d504a60d0c44e83891c8101be022818304c20b9449e9029041a28c4043402f801e00f403c80032f5e00bc77f8e331dae099c77b402f81624d04037802f027a00ec05d809b1dc102eec4f8268801f01e4a7e800e8163061428a8a9a805f5ebc017406faf5e594427b802f027a00ec22f82a5084500be0e78e3c801f000c03c9063007a4d04bd7813921c6137caa584e1024244bc24c8459016208643db800f00de00bc086406f8f6e3b3c78e8f2b1de205c41a1878119ca33a45ee8805101633b466c854b037e1762017c03b007a4d0410c802f30ba055c77490cf1d8d00be77681191e41003e71c8e350982074a001c02f017601e4bd7803d0272025c0018eff1dfa3b5c255949902a63b9c007819e800700f4022802f017601e4bd78129095652640a9811301ae07f43388139012e000c01d80fb001f011404a806f001d03ee13798671b15003e33893f3008a05dc05e9583023e5e5c9478109044a07bc927878703b66124310819b2e71000ea0a84590ce24fcc02281391c7638e46ad8e311c6a131493c800f126e22bc7168843108a047c8ce979710be22fc1128551000616cc0f0892081af07f422c84ab293219c404b80d7037a03ec137411383fa116433880450272025c76f8e2f1daa3b6401d986701f622bc0de8edd0226108cb968ec0837b19c409c81850a2a5bfc11a81bd0389054e49e946b048904a6bd781391e463b8471e84c50076088c23591ed03263b3cc4a919c805f00f403c81292f5e02ec76b81dd012e00bc11f412983ba19f405d80792f5e00f404b802f02a604a40dcc2a7046504a6bd7867d012e00bc0a9840d1c7638bc1218e31098a159c301878502c5000e2128421000613dc539919d1c5900be0228139030a145406b96ff03724d347e4802f037a04a40e441dd807a01e405d81dd1dae5ebc09c9441047d077601e867d017601e4bd78139012e5944a2084f702a6077409c84e705a6008c6c282e52c46060c14a97af08ea113c2298cdf10ae0dd422581c9156608da0eec40d0cfa073c01d8233027a13142b3845f065e108a0e7ce2f05de38d20a9c1dd1c71035671d96251c5d02ee03c97af007a04e414990e32a962bf4a7e97a509be44bc24b93f301763bfc7918f1d1c7a3c2c77881131d9e05dcac180d48227159c26281710686064c0a9886110c622fc42381f481ab57d4a5f93b320aa08b205dc07909be125cbd794fd225e138422c803d02725e941498afd2a96438c08f80bb1c66097c77e40bb8176044c06a81cf06de07b20fac247280d07b678484c503d9073e3c2840d1d9a50c426285670c06058a06aceef1dd20354b59411fa7e607d4afa90552ac1044e2068e3b1c6213142b386030f0a095c0b140bb9c723c6c08f8f0701aa22ba03cc0790086006406880c9029e627c0a14079807a073c9a08141018e00640a780d10272011433280bb025a15b403c81430242059c0898257068621e445c829e82430a4c57e818307fa36141bc81c903565efa03cd3410282031c1498afd25de01e406e836f02cd02ee022829315fa04e40c28d572dc6145483d81b9269a462c01180bb04f608a483c81210782188c2418562839f073c0218019007a) (ReplayFast.packedGroup 6 0xf6aa5800c8027103c26392f90d0900469ed91c0801b043404e81230026064c2b3800d01c60372006c10d00de053c330809d0246004c263800d007a210c425885f1f5a09d400880d114e6026201ed44900790036086814f0cc20274091801303260524263858901fe05fc8f98f7b10c600348f4406f813a048c009810d098e09dc335807301fe4acc03780d080e7043413b809d02464f9c009c141021a027c0a78661013a048c07487e3011a004c068840d020a180ca9388af053e465c01e80fe8027012404f80e9021a053c364807304ca025404e81230ace031c0b284c70006025cbd680af0026059c0bc825b011e0a44bdf82111a8a0314305919b069e0a8a047c179060e0332009c78504ae318c05889050026023a04fc09f01ae02740918567021a034420680bd027e1b44263866b2516053205ec0d1013a027c12e8123021a1024a5b8143007611ac9ed88af245a108c93280fe813f01cc001809e80e7043403980bd0192009c0a181b7154a0344c3780dc817b01cc04e8123021a035c06893db115e02f4735852901fe458c0a140bd813a01cc06b80d1081a000c0b380bd04ba1de43c0813f08121a7cc3e82bd244a14c206bc0c7141102f608680730cd6027409185672a4e23ac08c80d1017a13dc27f947b01fd02f608684c700e619ac04e81230ace232445f952711d60464068868501ba097406381650b124d142cf85e302d6064409f8139017a4fb406b840903ae0af208cc589311e48ac0c890dc80e702740918567021a131c0a78661023e22444868add109601cc06486c904ee318c0b385290231047e086814f0d9209dc4fc40e9821a053c364809d0246000c09f87bf0efa084c0a7877d013a048c2f1810d0f7e1b243308567098e2244074891b11e61ac4318880c80e702740918567021a0a4c13880270286259c0394119a1de050a087c6032e8901be0379290821b000c0af410581ba131cb0c810c8207050c05dd2ef01b9027604e80bb0006057c0818141268203fc65d81e901b9040e04e80bb020a050c97780dd00ae040a082c09d01760134081c00302be131c20682770cd63eb48e5409d8206043c05d803b020a11ac63b804d013a3b042b68118813b4d0465d8ead013a3b6208cc0bb021e00ec082846b098e103408c91190845046608180bb021e00ec082846b18ee13dc27f8ead0272269cbdc8ed8820b040c05d810f007601340018ee3020a3ca42358223312620cc9f884ff0bf620dc75e893d26823bcc7688253052d0416087810300063b8cc4f80ba8207043c05d840d000616d4aa594fd0232372c7868f290982117c8278603115e408c45d930f15ce149c30c93bf1da215b4447866302063bccbc983fd1fc63af2081c56d0f0a05c47378131020a040c0a84119a9fa552c087804d01760464785809d1d764d0408ec92d1d9d0466a7e810f01765ff4030c661098e0a4c346803b081a413c2358603116e22bcbb7890d111e0944ba297490ada1e147878ec71dd205e4030410faf5e02ec0018e3f098e552c71e94fd1c6a1174086c6852fde22f205dc0bb227202ec087810c82271194c55410f8006057c0b2813b186a0372086c0bb000e050a05dc0bb01a1042613b84c702ea028205fc04d04e20bd205dc10909563bfcbd78e33021a000c7808d9d092a16240878ef70a6e290405d85d703561c2403680be821f1b243309537040e15b43de8ec503422baa086c0031e02116423a821a8213000c06897af1e0238cc026954b1dfe1984086845908ea3bdc36493330212081a086c4db01a104262b2856d0f7a176c0d08ec4820311d48e740fb8d1a37e2036c475120601b422785371482175c1eb87db2e4a45dc84e40e78d1a37fa071c277021e2ac206bc0452b060cd42b540cf812e00a205bd5912dfa5882010c903004202da05fc4751206005c8e78537089e1c1c05d9725291240c4a3640bba5be114205cc1c1250502de8e789032d563eea04fc09705150276aca845d1945018e1498afd08f2018c8e1831b22c901d699f80230505003e049852a8007000c89c800e80873c6c0428edc801f00640a78075001e010c00181650192050c09d804d047a037204dcad107522e32042c4c504fd01d6007804300ea0064001809702b205840a081230192050ca24828710862124550885f1102021c07f8029025a088c04280998c7e059a042c4c5032609640428a732d1a58d499183dd07be02e405b85fd0c02198c06740878086050ca24884310be064c0b280c7016626748f98a9d02ce04b40b594050f3612b428890d700f315dca1d400f80060b44007813b00ea050406e84c1010e04b404d80750282000c00782d102760374043812d098207cc1fe8075028203fc0598003001e0b4409d80dd00ae021c0bf812d0ada1304207866511a2219c0a8818d1fd601e40a14087803212b42ba8511257e027c266851d01221ecc09f8a19218d003e001809900ea04b40a08123098a026c001800f23ee050c09180750282026407f817f1cb9003e0438003001e026403a812d0282026e31f81f2810f026403a80870259026600182d10a3e000c07f957100ea000c0a0812305a20374880814308ca02cc0c980c70a2212b44ce8a8f150a059c0b58617252a4d342ef408781fe0504091902101b901d604c804300ea160465d8003311e03fc06480dd010e)))) (q (q (ReplayFast.packedGroup 6 0x15202fc00d2f5e01840478055012e015c82788b7121a180c04380030552017a04bd1390019025612a8c6c811f552c0064087a1c60032042c4e1001901eeafd80da80ef094c064407381263eea037c66518c615b4c4e402f8dca1b6401780fc800300046ec406d80023a72031c0011d4d01860008e2880bf0004754405980023a5a02bc0011d3501560008ea480a70004751404d80023582023c0011bb9010e023800c807b184c214923a8053032412a814e80432c041508b18801b000405240079c72009c0008e3924265ebc06140039d420006037800101ba000c01e800d01a2001c0898142801b01bc0008003007a0374b0c98aa800301bc006800102463434068840d007a4bbc0a1853700aa000c33084c70cfa4f4c00fc8af053d000e006800100063c940af84a9003e0084786401f807a000c0008f2502be55cc78084a9148a38fc82798bd115d0036001800d1e3e003400f8e39007a09dc01480731e0d00a601e800d0d9209dc00f8e39025a000478d8661098e040430b92d521dd007e00697af0259000600f8001010a00f2000c001001a010c0148afd025a147c06840298002010c2da800d012e44cc0148efa808700042da8003001a025c02180291e3d010e0218001027200f4026801f0b6a003404b80292f263b2c776817700da4cf43bf8f208087010c01e404d803e0134000803d000600340648edd1dc644cca7586611dae0924760401f801a007c03080010b6a033a021c571081a2b7442581d0803f007c000800d025a050c21e80c8803f0004006801f226604b48808142803f0a4c000803d0006007c02194eb2f5e38cc71f8e2d081a034a00fc293020d000601e800300de057c364806f001a04b402b807702f654d4068803d00a6059c000800302be131400f814318ce453c031813f01ba1efc02f401f80de0034096805700ee05eca9a80d1007a014c0b3840d0006057c33084c500b2021c03d88911236007a043c06f001a04b402b807702f654d4068803d00a6059c02c80010006057c2da80870ef201b2043c03d001a04b4a9a80d102f6000c0af8661010e10248b8806d070a0dec5ef4087801a04b401e8003027e1dfc6a19225287a588203dc00d025a01dc0bd953501a200f4029816700b20134001815f0b76042202cc001081a00f4001815f0cc219f43df813f08120a7c8b8806d115e0e141bd975d0b722f7a000c03d0006057c330867d0192009c36780010286016417991b7017e210c2dc8aa106d62b2a029c00d025a54d406880530c0600f2029c00d025a01ec0a1953501a200f4001815f0d92413c02988b680f755bc0134053807a000c0af86610b6a243448d868904aa05340648053027d01de006812d007a000c0af85b5012e05040c9807b01a21444256807702ce061c4c59405027e07c43d686cb0f7e021c60d83fd1566288c5694077828201dc4ce814280f7050403b8143009a0ab401e4077832600f4001815f0cc2003409684c5004e55bc880816701a205b42068f7a80a70034096857b018e059401e800302be0ffc0c0961b0f4e096c1d990d7075e0b7406886c9244a0d2c029881d01ba4a9c9e6407388ca461a021c5b5007a003401380431c7101be01e8003001a438c78f97af1c7253f478397fd22723bea02fc6610c360024358405780ae03fcab9800d1d6d016601e86cf278601dc43d40579d6200f40018ebd01fe003475b97af1c56556cbfe8eb280ab013402b8102807b017c0a7800d025a12c4063816500aa00f40b34055812e000c02a815f04ee003409684b100b2048c037813f0f4600a4ac880ff27d20502037c0c90006057c33586d90f7e02fc083405980aa0324006812d24820344001815f036e1b540a1805301750156006812d2482034425880c70006057c0b2825d00f604fc368805301ba5d4c0a1804d00aa15d45209475105e06ac0924055801a04b4001815f0cd609dc26384b1012e048c014915501fe247402a884b00b202840a0818d016d017e02f80031e52003478e955b1e1655ccc5d8efe80bf0034a9890e31df6017c76e8003001a3c7c0db8061af5e38e202fc00d21c6000c78f82771b72097402f8e39046207dc816405f8006003478f84c70956136423a8f071f6e548a01ed31b0e1e1bec3049460804311d401040138cc21b24103401188d60042006c00d2f5e003403994fd00be00f4009808f00de018477b4073813a00f4009805f00de5ff41159536807b000c0378f01013a00f4792406d821e41a4827403d898a103402f8567049e004e0378e331abe000c71f808f0526069402f800d0c06025400985650ada38b401e8073120a22ec3428e3508ea14dc8e78925036900f60098565001a025402f806f1c66180c01e80031c7e0654330808f0526069404f810f015a241471588bb0d0a38d485487c900d9027e2b68e2d1c66180c2c487850b1a163c2c58e311a662fc469b817d0de1004e006809500be01bc719803d000638fc0ca840d0cc2131c00988c71c6a210c4898475120602d48c2409580be01bc71980031c7e19840068e3b0ace004ca7e8e34811f017c037803d000602740478e3f1c5e38cc0ca8e3b098e0b2a047c04d013a017c06a81b9013a017c03780e480e738fcba48e4080bf01bc01e8e3d1dfe003401e805f1e1611d4270800c80bf117c01e800300be3ca2037d1390019) (q (ReplayFast.packedGroup 6 0x4544001400782b62b5a002c003009a39040038023000a508471c4005801e38ec2b3804b1c7a0134720802300b238ac33280091c5e09546ad8d5f0286100402d8e2d016605bc00a91f3031a02ac709949104ca38d408d840f097a54e48dc884d000a036427f8062802b012c71e80091c5e050c432890d2272005202dc19d06cd013602c8e2b009638f433280091c5e09540078e3b00be38e43be91d3120a242ca9c904b1c6a43b4034816f275a38b2011c0591c56012c00482630046390402d95cf1c6238ac0048e2f001e38ec0258e3d1c5a01342b880b306860554890820880b738c40258e3d1c821dfc0048e2f0dca09540078e3b1c721edc2b381730bc627c486480b08047002402582631c7a38bc12a800f1c76356c6af806b1c5a008c82a819d275a02acc6b9491181a0194924854f00b5008e0358e2d028606749d68023225e05a2035ce310012012c13180591c5638f47178255001e38ec0a181490ae202cc1a1816d02aa219443b8b631c7e0864574405980d6016471c406b828653ac71684a9009638f48998e330cca0024717800f1c76414c48295fd00d501660258e3d028644cc7198665001238bc0078e3b20a62414a9c8e3529fa050a003c007028612a402c806ba93238d202cc0070a2a144471980ef00b238fc0258e3d042a01aa003c14300c6016471f804b1c7a003c71d84c3000e159c03586cf2d0d01ae0048e2e80b3050c02c8063a27238ca02cc0091c5e012c71e86e100b238e40258e3d09ee180c0318e4100d638c40a18e391ab6357c0019883246213844e0818d033a1164bfd8e2a80d7012c71e80091c5e050cb46890920ce108422c84e080c70024717800f1c76012c04a8e3c80b3012c71e80091c5e13dc28a80ef062100260258e3d001e000c02f81430012534c9c4800704ca38ec71f806300b238ca031c4c30d92159c2068ddb2621002602f8e3900c60024001804b1abe356c71a8e3f097a0a0447180ab04b606740e94063801e38ea004c00f1c76002489c814280130a4c1138e3309861984001804b1abe38d40ca861b00124b5c359825104ca238a02fd0e30285012eaa58142803b17a400d4015a0a638ca007c00326d6003cada81a9009601fc26f400f801e06a400a936b31ae44d4ada40178efa02c200ac9c3265615fc0d485dd02162bac00b8217093e2224b61936b002a01bc110801d0d3a1a845dc83a92cca062c022813901ee008c99f401d801e06a49b598d700be56d200bcafd05260c04025401583525b0c0498015003a438c99f98d7260e56d401180170002524484681cb22864caca7c832522ee012c82f971100ea062a025d5b50352635c0078288803b005400e81a92d8605942a49490803b00540d496c3001e4a34025922b0a6e018c0a1806b003a1ef4009c14f01ba004c0af406b9bd6051c079812b02965ffc70b4063809606a408580492d86430ca2c87c902ca466a025d36b00de4ad4946933f00d2008c00a8527001e0a0c0688143025a057c0a080dd097e15b422f930b06c500969a39060802b4dac99f81a90bba1f4400794df2b69003e03181a92d8601b499f8023003a1f4c3eb806b00da44e400c814f265e01b489c804b004a05fc064933f001e00540a0406b8b025f52012c085092a581c03684af267e019c012801700464cbc946810b03f6018c12589e304c6466c035408580da360404380852c0e042c0318604810f44dc03640858afa360403680c702ca1812036c06d00320212036d12f00964cfc00b80230352581c036808705060004c418145038e0734b5183f92259021e1018085a65e01be06580d080db06a42ec85470a8a581c99f806713c601942708203265e032c088831300d206a482f841480974cbc049834521c6032c02580d080d72d040fc404b80c606a4b61810b012615d486184ad00961aec035404b812615d42888c83109e1ccca2c401584aa006408581a92d8607ec031932f2a7a00540b3826306b20d0c5de919b22ae062a00ac06500ce012c0d496c3251a0dd4a1f818702860374096856d04aa199420780ff007202cc89382230dc220e441e9813002a220412082aa80c700040b2400f80ca005c01181a92d8605140318165001d018e3eb911f15d6153447b404d837638c2023d5cd25ce2222000c4df15fa000c18182f72f5e0a4c11b86ff09561c4400091390c2a125418a862918a22fbc2a58f7e8003000402397af09be356c0ec84a71b8a31546ce4001808e1c44181847b1b1a1a340008281271218a46c6804708f61a34000844322a1011e023847b01ce1a345648dfb1ad6552ca7e90e31bfa37cc57b80fa808f3734181829306020a24383804705260c0438687e106060bdc96c823700c601b4026829d19621aac656406d988a310c3558c4a80c736f402392d90e260c14383890f0a860c0438687e106060bdc14982370daa0dc42d1404d9a7234fc3578cae808f0a4c1808303051e011c38687e105ee5ebc0268707046e1b541118c5b18a61abc6124061868601ba02fd6c50395015e7188ef11de63ba4bfe8ee680ab0f5420d400d8126000e00697af00c2000c031805f00da023c02a97fd2272015a02fd4fd00190166253949880a71de454a4003810e000c0478055001a5ebc030809700ae413c457805f010a11d4036809d00b244bc33280912a72014a04ec08f22d2) (ReplayFast.packedGroup 6 0x1e457e8029227202bc027804180ba019403a8041008a019a038d0e3005101ae036800701223bc401a8aed009a0be4199832d01022a0a032c05d00c9011602289d700090136038806a800b01340024045808a001203ac481000901ce09a8004804f009c002403f807e0012020c0410009017602e8004804b0bfc012406180c2138a02fd543005d016e8b4802e80b300d48564009801205fa02bcaa5005d013e62a802e809b0174044404580ba022a021c00901fd00d6111802f803653f402a402388ea027a00dc0230402006c03a800b00ae003c02f8567097a1034042832f0169008e02c801b00ea003c02f8567134e015a00dd0e300a9005ea1e950f00d1002e03e913900a90026004809d0016053c09680d1311e050402a86e100460262004d809001e048c005812d0032057c261800900aa04e40229651233a059c24581408013003c00c8009002e006c09f4009801203b407080dd009a00bc8378034805f01348a9401780aa04e40e393b900c6003c0b38019001203740a080d102be048c04b840d09860994027400b801600240a58017013a147c08b40178086283a005d1670a2a034404e800900f6061409c8d572dfe287411a8a2f059a0f0439b88730aba111c0cc400980b60024c0480d08013003c046814f001204b43be80170016095403f4017801e103c3be800b00fe045401784bd0ace005a005c009001e103c21c988f0c7e0154005808f01662a5202dc043000a107404e803b00b604e4004809d00320114a358167014a4674039812d0282280c0af40a5813a003c21c80191146010c002845f0076014427b8423115e22ec573809d0086001400c9215015900260c2800901a202749fb80a48013002428f40a58086001420e809d0076016e00c8043000a003c00d80a52dea03d2004c2d3059a50a2003c009000d000e02d800280f701ec00140b7921e000a03bc993000501ce0048076807b01cc0014029801200a2006c00d0079009e0048026816b002413640b380120a1a058c00d05350236004808c815f002453f40ad80120622019c009006502ae98f80028153584c00140a7a75a000a052c0091dc9028e0048f8a8143620c001409f80124f24001409d800600240654097a712000a04ad3950005024e7098002812302a4001408f83fe000a043c00d109d02160048ee080ff0024097407d80123b5a03cc0091b2101d60048edc80df0024205406d8012098a035c009046d017602e8002806b003401a40698156000a033c0a70005019682c800280c706740014061834e000a02fc0091dbd01660048ee280af002476c405580120322026c0690005012e00180671a41007e0068003159a0154055400b831e049c2b880ea8013017c005801f00120934aa5801e8013002c00f8009008f552c79440098006002c00f80092426001402384a90956047478e404789be007a005c01f2272002c09b80028017000c02f829315fa037c9098005008e48740058da12ffa3742023c047000601a420182ff05fa017c1498afd001e037c909800500b2227c02580a306760b0a023c003014e0bfc17e805f05262bf400780df00c2011c02c943c808f000c00f84e108b219f402f866529020bfc17e90e305262bf400780df2426013402b805900c61e140234061a9fa007a025c7df15a6012a02fc00305262bf414089ef00c901360018009242600147808ef71d8a3bec20784bf01e1011e0019213000a00ec33e8603009a5afa011c17104ae018200fc0032426001402380dd081e008c0a780090282003c0918571097a017c00f80d080bf000c0048141008e003c091805f01fe02cc90980050072037425e857100a2103c011814f0cca01ac096817f1f5a12444688f7b1226218c416818d231e45d4120985702bd01ae001804701ba003c0918009028215c4011814f018e0a4c57e9213000a01ac0af828100cb46049ca988300ca100c7c7406b801a144425680c700d6435c807807880d719940b5818702ce095c03e88c32a45017e06e8009028215c425e805f0046053c1498afd0a3e18fc0f9812c80bf000c909800501a2008c0a7840f003f45f400f40478006534c034984301be384c0018023018e0a4c57e800f0246068c0af814f00b204fca1e97668047000c1498afd0032003c011813f0812011c06e93ef27121d640ef4047800600640af80090282003c09185712426269c0024023801e005601681228013000c00a800924260014007819d2916048c09f80dd22ea4fe40af401580060a4c57e819d08126354b9481cd268e09f405540098012438c02f400989c211d401180150012011c3ef80638006037c31590e3198e3c82025c04b1e050136001921300d5012e78797fd1e59008e2c4800f002a017c00487df009a552ca7e804b0dee1c043d880030e921624909800500461b743be8d511a7a1fbc6aa404b8006012c06f8001002a018c189406b84ae015a004c00329a6002202fc003001e0004025954b002a037c035805f00b101ae37b87012e52609c5ff40638006067444f40098006137c24b801501be0a043618009015618a40d9976c80bf000c26f84970002012c00a80df05024fcc1f98f8e80b3087c189404d80060004025954b002a037c0ce8dc913a1011e02380028097000c03281ad014d008e7938e0f1c4e04cc7114015800609f40d880aa8013))) (q (q (ReplayFast.packedGroup 5 0xa545fd80330039007e00980150fc600240548003000a01bcb058337003b00d450b40138006002400a87e32f86004a002c0750009000e00a80090fc600a40018013804200b423e4003801a00a40048023001e005489c87e30006079c009801d07525f22009c00d001244e40118029000600540f3800f0fc611f400f84ab0146004a014c00d0012008c0138015227200a401e838f006e079c0184017801e1d2c00b403d802a1f8c00480a900de582c0108337005a020c0138035018100b6007801f095601b2014c00d0012008c89c8efb0012003c3f180a9002a0e7c010960b0046002c01380290bc63bbc3c080350dd63162014c00d0012003c0df81c30fc602a400a839f00de0cdc04982fd0042582c011800b004e44e4014855d1296225c04140298fc6150c385889704462b3a00bc0a1002d0086006954b0f6d0076a8590b700d10016039803f000900560068009000244e43f1800f0046002c00a8b1d0e96269400b801f012a0284255936d163603e41fc83ad161a0cb419887fd004100563de80288013003c00a800d025a053c006877d00aa1b94007802d003a199487f8009120a018ca9c809301b900de0318783014d007602a814f02461b9401b90ec80272d2c04d880316ed0036871801d013a003c0068047004e048c0af80d10f7e0124968801280532c4c58e87ef0fee1fa458c8b0d15122c6a006c01d001a44e4014400d807a059428884ad001e011c3f18049286e4b44058800d269a0bfc18587490e96061c0378ad2801b144425694370c16133428e80470fc60074439931b010e34440064047803a00f489c8045801e023201ec01d005100c60198035157900ae0af805901b9007687180310056003c00e813e8063006401587af096200f4007803128422c142aa8579103e01843f0403d880200ae01590e3005b003c091402ba1c600ac25880550032059c0af80432b2207ac0a0402ba1c61e8c09f802d00321e8c2588165018e048c01e8575005614cc05c404184160132019c03306724502011c027000f008c020803b08d6552c003976f00ae3c2a011c0410d52008a020c0450082438c100804f1e39011602090e31e3d0106a7e804108be013c023820100d600041008dc901420bf4048807706ea3aec001806480833c34100804f1e1500ce025804c8053438c04e80d0800f003c0149139015e01146e28dc9008211ac0388f1d010a001c791805d1e560a14794809500ee0244055803302d6335202ec045005244e40578dc51b920104235805d08ea3c2c02b8f2900e2011478e8dc91b8a00a489c80af000e100403b8003006601967f18ece80bb1384014404584aa) (ReplayFast.packedGroup 4 0x543bc981e8003003400b80350042006c00286e1001e19f400580010cca004c1fd804d0082083c00c86c510f61f34a9c801480033114610800107420e7c62c8595176d003e002867d002e0074007802100360044010801b000a1b8400687c310f9005e02780048023001401a86e1003100360178005001a00ec0088017006a1b84301846b0cb2185c00f4011801a014402f8004800f015c0084005800e552c0024021a9fa001200fc0b70009002e00580ae803b002c4dc4001800230ba006c00d00163bea00cc0010561000e0018f0e802f0034783401580163bf2009c00b1ded00460058f00801f002c773400980160022003c00b000a001c77f400ba2720012004c0031e05000600294fd000a44e40118ef707b600240138003001a008c00791391dfa12f42078efb1e06552c4bf85671b42002c00086e12a460574780852709c2024404a80a1004a014c33d4009801a0014011800f22723bf477b84bd081e3becaa5897f0ace5b1a002c005004e003c0088fa90011004600680050086006401380390056057c0078123025a11c400880d080130034068801902be04b409180110085001602280038012000c01191392a9602ba001c0090fc60054009800500060e840104005800200b41fc80168007004c3f18009000604e4002801f0306)) (q (ReplayFast.packedGroup 1 0x401080050012016c00140018042005c00980070042006c00280170cfa002c33280010022008400d8005002e1b84009800d10fa21ec55095390d16) (ReplayFast.packedGroup 0 0x4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43146 : (runProg 6 (evenMask 217) (s43146,get4 s43146 0) p43146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h52 h70 h72 h80 h82 h85 h103 h108 h112 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s43146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3279,Z7846,(R u1 Z3 1)⟩,⟨Z936,(R Z4442 u112 112),Z936,Z936⟩,⟨(R u80 Z1648 80),(R Z5187 u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2552 52),Z6564,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨Z177,Z3550,Z177,Z177⟩,⟨Z1184,(R Z4666 u112 112),Z1184,Z1184⟩,⟨(R u108 Z1862 108),(R Z5460 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2762,Z6860,Z2762,Z2762⟩⟩,⟨⟨(R u27 Z522 27),Z3794,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2137,(R Z5739 u120 120),Z2137,Z2137⟩,⟨(R u121 Z2935 121),(R (R Z6999 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z707,(R (R Z4020 u8 8) u72 72),Z707,Z707⟩,⟨Z1518,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1518,Z1518⟩,⟨(R u101 Z2317 101),(R (R Z6034 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3174,Z7644,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3315 u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z1007 52),Z4504,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1733 u38 38),(R Z5323 u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2633,Z6656,Z2633,Z2633⟩⟩,⟨⟨(R Z326 u5 5),Z3604,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1212,(R Z4714 u120 120),Z1212,Z1212⟩,⟨(R u101 Z1902 101),(R Z5505 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2802 u120 120),(R (R Z6895 u6 6) u70 70),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3835,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1400 27),(R (R Z4815 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2162,Z5774,Z2162,Z2162⟩,⟨(R u57 Z2952 57),(R (R Z7026 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4078,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1541,(R Z5032 u120 120),Z1541,Z1541⟩,⟨Z2361,(R (R Z6064 u6 6) u70 70),Z2361,Z2361⟩,⟨Z3197,Z7680,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3382,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1053 21),Z4546,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1788,(R Z5393 u120 120),Z1788,Z1788⟩,⟨(R u52 Z2657 52),(R (R Z6730 u6 6) u70 70),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3649,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4755 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z1971 37),Z5606,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6920 u6 6) u70 70),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z608 80),Z3879,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1447,(R (R Z4847 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2214,(R Z5851 u112 112),Z2214,Z2214⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7122,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4176 u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u27 Z1566 27),Z5093,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2392,(R (R Z6084 u6 6) u70 70),Z2392,Z2392⟩,⟨Z3231,Z7745,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3445,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1139 82),(R Z4606 u120 120),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u52 Z1824 52),Z5417,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u37 Z2703 37),Z6777,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z492,Z3713,Z492,Z492⟩,⟨(R u82 Z1347 82),(R (R Z4776 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z5677,(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R u52 Z2872 52),(R (R Z6979 u6 6) u70 70),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z665,(R (R Z3990 u8 8) u72 72),Z665,Z665⟩,⟨Z1502,(R (R Z4867 u8 8) u72 72),Z1502,Z1502⟩,⟨(R (R u108 Z2274 108) u112 112),Z5958,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u57 Z3112 57),Z7280,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u82 Z920 82),Z4292,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1621,(R Z5144 u120 120),Z1621,Z1621⟩,⟨Z2437,Z6202,Z2437,Z2437⟩,⟨Z3263,Z7788,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3283,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),(R Z4456 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u80 Z1652 80),Z5192,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u82 Z2574 82),Z6590,(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨(R Z189 u72 72),Z3569,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1196 u85 85),Z4676,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1880 37),(R Z5469 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2776 u38 38),Z6873,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3813,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),(R (R Z4800 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2147 108),(R Z5749 u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2939 121),(R (R Z7004 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z716,(R (R Z4027 u8 8) u72 72),Z716,Z716⟩,⟨Z1524,(R (R Z4895 u8 8) u72 72),Z1524,Z1524⟩,⟨Z2329,(R (R Z6040 u6 6) u70 70),Z2329,Z2329⟩,⟨Z3181,Z7650,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1016 82),Z4514,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1750,Z5354,Z1750,Z1750⟩,⟨(R Z2644 u116 116),(R (R Z6713 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3616,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1222 u8 8),(R Z4719 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1933 101),(R Z5538 u120 120),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2806,(R (R Z6900 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3858,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),(R (R Z4826 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2181,Z5780,Z2181,Z2181⟩,⟨(R u57 Z2956 57),(R (R Z7034 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4114,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1546,Z5065,Z1546,Z1546⟩,⟨(R Z2376 u112 112),(R (R Z6068 u6 6) u70 70),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3201,Z7696,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3388,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4562 u112 112),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1800,(R Z5401 u112 112),Z1800,Z1800⟩,⟨(R u52 Z2661 52),Z6745,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4759 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2011,(R Z5613 u120 120),Z2011,Z2011⟩,⟨(R u52 Z2860 52),(R (R Z6924 u6 6) u70 70),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨Z1470,(R (R Z4854 u8 8) u72 72),Z1470,Z1470⟩,⟨(R u108 Z2253 108),(R Z5857 u120 120),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7140,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4186,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u91 Z1585 91),(R Z5111 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2401,(R (R Z6092 u6 6) u70 70),Z2401,Z2401⟩,⟨Z3240,Z7756,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1150 21),(R Z4622 u112 112),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z1831,Z5433,Z1831,Z1831⟩,⟨(R u37 Z2714 37),Z6829,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z499,Z3724,Z499,Z499⟩,⟨Z1352,(R (R Z4782 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u121 Z2093 121),(R Z5703 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2876 52),(R (R Z6983 u6 6) u70 70),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z670,(R (R Z3996 u8 8) u72 72),Z670,Z670⟩,⟨Z1506,(R (R (R Z4876 u8 8) u72 72) u112 112),Z1506,Z1506⟩,⟨(R u37 Z2281 37),Z5986,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3137 121),Z7337,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u82 Z924 82),(R Z4354 u120 120),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1630 u16 16),(R Z5161 u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6454,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3267,Z7803,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z4470,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5218 u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u82 Z2586 82),Z6606,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R Z193 u72 72),Z3575,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1200 u85 85),Z4688,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5481 u112 112),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2784,Z6883,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z554 91),Z3818,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),(R (R Z4804 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2154 108),(R Z5754 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2943 121),(R (R Z7010 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z738,(R (R (R Z4034 u8 8) u72 72) u120 120),Z738,Z738⟩,⟨Z1529,(R (R Z4901 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2341,(R (R Z6056 u6 6) u70 70),Z2341,Z2341⟩,⟨Z3186,Z7655,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1027 82),(R Z4526 u112 112),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1760,Z5373,Z1760,Z1760⟩,⟨(R u52 Z2649 52),(R (R Z6720 u6 6) u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3633,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1227 u8 8),Z4728,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1939 101),(R Z5571 u112 112),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2827,(R (R Z6907 u6 6) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u80 Z596 80),Z3863,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1424 91),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2195 u44 44),(R Z5785 u120 120),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2976 121),Z7107,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z764,Z4142,Z764,Z764⟩,⟨Z1551,Z5078,Z1551,Z1551⟩,⟨Z2380,(R (R Z6072 u6 6) u70 70),Z2380,Z2380⟩,⟨Z3205,Z7703,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R Z4575 u120 120),Z1095,Z1095⟩,⟨(R Z1813 u103 103),Z5405,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u52 Z2665 52),Z6756,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5648 u120 120),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u52 Z2864 52),(R (R Z6930 u6 6) u70 70),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3978 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1489,(R (R Z4858 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u108 Z2263 108),(R Z5869 u120 120),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3052,Z7165,Z3052,Z3052⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4218,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1592 91),(R Z5123 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2407,(R (R Z6096 u6 6) u70 70),Z2407,Z2407⟩,⟨Z3247,Z7762,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z141,Z3514,Z141,Z141⟩,⟨Z1158,Z4646,Z1158,Z1158⟩,⟨(R u108 Z1846 108),Z5441,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2729 101),Z6843,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z506,Z3747,Z506,Z506⟩,⟨(R u27 Z1365 27),(R (R Z4787 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2106 121),(R Z5710 u112 112),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2915 57),(R (R Z6989 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z681,(R (R Z4003 u8 8) u72 72),Z681,Z681⟩,⟨Z1510,(R (R Z4882 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u37 Z2291 37),Z6000,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),Z7367,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u82 Z928 82),Z4363,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u80 Z1640 80),(R (R Z5174 u112 112) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2516 121),Z6494,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,Z7809,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3311 u112 112) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z982 91),Z4482,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5294 u112 112) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2597 52),Z6620,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3593,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1205,Z4702,Z1205,Z1205⟩,⟨(R u101 Z1893 101),(R Z5493 u112 112),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2798,(R (R Z6890 u6 6) u70 70),Z2798,Z2798⟩⟩,⟨⟨Z560,Z3823,Z560,Z560⟩,⟨(R u27 Z1396 27),(R (R Z4810 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2158 108),Z5760,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2947 57),(R (R Z7015 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4042 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1537,(R Z4917 u120 120),Z1537,Z1537⟩,⟨(R Z2350 u38 38),(R (R Z6060 u6 6) u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,Z7665,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1043 21),(R Z4539 u120 120),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1765,(R Z5378 u120 120),Z1765,Z1765⟩,⟨(R u52 Z2653 52),(R (R Z6725 u6 6) u70 70),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3641,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1238,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1238,Z1238⟩,⟨(R u37 Z1961 37),(R Z5594 u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2845,(R (R Z6912 u6 6) u70 70),Z2845,Z2845⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3873,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1428 91),(R (R Z4841 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2203 108),(R (R Z5843 u112 112) u120 120),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2980 121),Z7112,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,⟨(R u27 Z1558 27),Z5085,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2385,(R (R Z6080 u6 6) u70 70),Z2385,Z2385⟩,⟨Z3209,Z7738,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3437,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1110,(R Z4594 u112 112),Z1110,Z1110⟩,⟨Z1818,(R Z5413 u120 120),Z1818,Z1818⟩,⟨(R u52 Z2670 52),Z6762,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z481,Z3692,Z481,Z481⟩,⟨Z1330,(R (R Z4768 u8 8) u72 72),Z1330,Z1330⟩,⟨(R (R (R Z2058 u103 103) u112 112) u120 120),Z5661,(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120)⟩,⟨Z2868,(R (R Z6973 u6 6) u70 70),Z2868,Z2868⟩⟩,⟨⟨Z647,(R (R Z3984 u8 8) u72 72),Z647,Z647⟩,⟨(R Z1498 u85 85),(R (R Z4863 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z5953 u6 6) u70 70),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u108 Z3097 108),Z7249,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u82 Z913 82),Z4246,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1603,Z5129,Z1603,Z1603⟩,⟨(R (R Z2430 u103 103) u112 112),Z6130,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3258,Z7773,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3525,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1180,(R (R Z4659 u112 112) u120 120),Z1180,Z1180⟩,⟨(R u108 Z1853 108),Z5452,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2740 101),Z6851,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z510,Z3757,Z510,Z510⟩,⟨(R u91 Z1379 91),(R (R (R Z4792 u8 8) u72 72) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2122,(R (R Z5734 u112 112) u120 120),Z2122,Z2122⟩,⟨(R u121 Z2931 121),(R (R Z6993 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z700 80),(R (R Z4010 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1514,(R (R (R Z4886 u8 8) u72 72) u112 112),Z1514,Z1514⟩,⟨(R u101 Z2310 101),(R (R Z6030 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,Z7387,Z3158,Z3158⟩⟩,⟨⟨(R u82 Z932 82),(R Z4407 u120 120),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u80 Z1644 80),(R Z5179 u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2537,Z6546,Z2537,Z2537⟩,⟨Z3275,Z7817,Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3280,Z7847,(R u1 Z5 1)⟩,⟨(R u27 Z941 27),(R Z4444 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u80 Z1649 80),(R Z5188 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2553 52),Z6568,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨Z181,Z3551,Z181,Z181⟩,⟨Z1193,(R Z4668 u112 112),Z1193,Z1193⟩,⟨(R Z1867 u116 116),Z5462,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2764,Z6862,Z2764,Z2764⟩⟩,⟨⟨(R u27 Z528 27),Z3799,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1384 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2140 u44 44),Z5740,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2936 121),(R (R Z7000 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1519,(R (R Z4891 u8 8) u72 72),Z1519,Z1519⟩,⟨(R u101 Z2320 101),(R (R Z6035 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3175,Z7646,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3316 u112 112) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z1008 52),Z4506,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1734 u38 38),(R Z5333 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2639,Z6672,Z2639,Z2639⟩⟩,⟨⟨Z343,Z3613,Z343,Z343⟩,⟨Z1214,(R Z4715 u120 120),Z1214,Z1214⟩,⟨(R u101 Z1903 101),Z5507,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2803 u120 120),(R (R Z6896 u6 6) u70 70),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3840,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2163,(R Z5775 u120 120),Z2163,Z2163⟩,⟨(R u57 Z2953 57),(R (R Z7028 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4094 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1542,(R (R Z5038 u112 112) u120 120),Z1542,Z1542⟩,⟨Z2365,(R (R Z6065 u6 6) u70 70),Z2365,Z2365⟩,⟨Z3198,Z7685,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1057 21),Z4548,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1789,(R Z5398 u112 112),Z1789,Z1789⟩,⟨(R u52 Z2658 52),Z6731,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3651,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4756 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z1972 37),Z5608,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6921 u6 6) u70 70),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3880,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u21 Z1455 21),(R (R Z4849 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2222,(R Z5852 u112 112),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7135,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z815 80),Z4178,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u27 Z1570 27),(R Z5095 u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2394,(R (R Z6089 u6 6) u70 70),Z2394,Z2394⟩,⟨Z3233,Z7746,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4608 u120 120),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1825,(R Z5427 u120 120),Z1825,Z1825⟩,⟨(R u37 Z2708 37),Z6819,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z495,Z3716,Z495,Z495⟩,⟨(R u82 Z1348 82),(R (R (R Z4777 u8 8) u72 72) u112 112),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u57 Z2067 57),(R (R Z5689 u112 112) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2873,(R (R Z6980 u6 6) u70 70),Z2873,Z2873⟩⟩,⟨⟨Z666,(R (R Z3991 u8 8) u72 72),Z666,Z666⟩,⟨Z1503,(R (R (R Z4869 u8 8) u72 72) u112 112),Z1503,Z1503⟩,⟨(R (R u108 Z2275 108) u112 112),Z5962,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u57 Z3117 57),Z7286,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u82 Z921 82),Z4296,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1627 u16 16),Z5146,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2438,Z6246,Z2438,Z2438⟩,⟨Z3264,Z7789,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3284,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),Z4462,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,Z5199,Z1654,Z1654⟩,⟨(R u82 Z2577 82),Z6592,(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨(R Z190 u72 72),Z3570,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1197 u85 85),(R Z4678 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1882 37),Z5470,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2777 u38 38),Z6875,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z546 91),Z3814,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2148,Z5750,Z2148,Z2148⟩,⟨(R u121 Z2940 121),(R (R Z7006 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4028 u8 8) u72 72),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1526,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1526,Z1526⟩,⟨Z2332,(R (R Z6053 u6 6) u70 70),Z2332,Z2332⟩,⟨Z3182,Z7651,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1018 82),Z4515,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1751,Z5363,Z1751,Z1751⟩,⟨(R Z2645 u116 116),(R (R Z6714 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3619,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1224 u8 8),(R Z4720 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1934 101),(R Z5547 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2811,(R (R Z6901 u6 6) u70 70),Z2811,Z2811⟩⟩,⟨⟨(R u80 Z592 80),Z3859,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1421 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2188,Z5782,Z2188,Z2188⟩,⟨(R u121 Z2973 121),(R (R Z7035 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4126,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1547,(R Z5066 u112 112),Z1547,Z1547⟩,⟨(R Z2377 u112 112),(R (R Z6069 u6 6) u70 70),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3202,Z7699,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4563 u112 112),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1801,(R Z5402 u112 112),Z1801,Z1801⟩,⟨(R u52 Z2662 52),Z6748,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z463,Z3665,Z463,Z463⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2016,(R (R Z5634 u112 112) u120 120),Z2016,Z2016⟩,⟨Z2861,(R (R Z6926 u6 6) u70 70),Z2861,Z2861⟩⟩,⟨⟨Z621,Z3891,Z621,Z621⟩,⟨Z1476,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1476,Z1476⟩,⟨(R u108 Z2257 108),Z5860,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7143,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4202,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u91 Z1586 91),Z5115,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2403,(R (R Z6093 u6 6) u70 70),Z2403,Z2403⟩,⟨Z3241,Z7757,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3462,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1151 21),Z4630,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u52 Z1834 52),(R Z5436 u112 112),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6839,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z501,Z3742,Z501,Z501⟩,⟨(R u82 Z1353 82),(R (R Z4783 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u121 Z2096 121),(R Z5704 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u52 Z2877 52),(R (R Z6984 u6 6) u70 70),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z671,(R (R Z3998 u8 8) u72 72),Z671,Z671⟩,⟨Z1507,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1507,Z1507⟩,⟨(R u37 Z2284 37),Z5990,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3138 121),Z7343,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u82 Z925 82),(R Z4355 u120 120),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R Z1631 u16 16),Z5163,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6458,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3268,Z7805,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3294,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z977 91),Z4474,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5221,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u82 Z2587 82),Z6608,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3579,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1201,(R Z4694 u120 120),Z1201,Z1201⟩,⟨(R u101 Z1890 101),Z5487,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2786,(R (R Z6884 u6 6) u70 70),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z555 91),Z3820,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2155 108),Z5756,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2944 121),(R (R Z7011 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z739,(R (R (R Z4036 u8 8) u72 72) u120 120),Z739,Z739⟩,⟨Z1530,(R (R Z4902 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2342,(R (R Z6057 u6 6) u70 70),Z2342,Z2342⟩,⟨Z3187,Z7657,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z1029 82),(R Z4527 u112 112),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1761,(R Z5375 u112 112),Z1761,Z1761⟩,⟨(R u52 Z2650 52),(R (R Z6721 u6 6) u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3635,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1228,Z4730,Z1228,Z1228⟩,⟨(R Z1957 u70 70),(R Z5581 u120 120),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨Z2829,(R (R Z6908 u6 6) u70 70),Z2829,Z2829⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3864,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1425 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2197 108),(R (R Z5798 u112 112) u120 120),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2977 121),Z7108,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z765,Z4146,Z765,Z765⟩,⟨Z1552,Z5082,Z1552,Z1552⟩,⟨(R Z2381 u112 112),(R (R Z6077 u6 6) u70 70),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3206,Z7709,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1097 21),Z4578,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1814 u103 103),(R Z5408 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u52 Z2666 52),Z6758,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z475,Z3689,Z475,Z475⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4765 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z5649 u120 120),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u52 Z2865 52),(R (R Z6931 u6 6) u70 70),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3979 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1494 u85 85),(R (R Z4860 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2264 108),(R Z5870 u120 120),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3075 u44 44),Z7177,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4226 u112 112),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1596 91),Z5124,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2424,(R (R Z6098 u6 6) u70 70),Z2424,Z2424⟩,⟨Z3251,Z7767,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z161,Z3517,Z161,Z161⟩,⟨(R u21 Z1160 21),Z4648,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1848,Z5443,Z1848,Z1848⟩,⟨(R u101 Z2732 101),Z6847,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z507,Z3750,Z507,Z507⟩,⟨(R u27 Z1372 27),(R (R Z4788 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2109 121),Z5712,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2924 57),(R (R Z6990 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z690,(R (R Z4004 u8 8) u72 72),Z690,Z690⟩,⟨Z1511,(R (R (R Z4883 u8 8) u72 72) u112 112),Z1511,Z1511⟩,⟨(R u37 Z2296 37),Z6026,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3149 121),Z7371,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u82 Z929 82),Z4368,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1641,(R Z5176 u112 112),Z1641,Z1641⟩,⟨(R u121 Z2519 121),Z6534,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3272,Z7810,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3312 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z4486 u112 112),Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5309 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2600 52),Z6622,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3596,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1206,Z4708,Z1206,Z1206⟩,⟨(R u101 Z1898 101),(R Z5495 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2799,(R (R Z6891 u6 6) u70 70),Z2799,Z2799⟩⟩,⟨⟨Z565,Z3824,Z565,Z565⟩,⟨(R u27 Z1397 27),(R (R Z4811 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2159 108),(R Z5769 u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2948 57),(R (R Z7022 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z751 80),(R (R Z4044 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1538,(R Z4962 u120 120),Z1538,Z1538⟩,⟨(R Z2351 u38 38),(R (R Z6061 u6 6) u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,Z7673,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1044 21),(R Z4540 u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1785,Z5379,Z1785,Z1785⟩,⟨(R u52 Z2654 52),(R (R Z6726 u6 6) u70 70),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3642,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1248 u72 72),(R (R Z4751 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1962 37),Z5596,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2847,(R (R Z6914 u6 6) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z605,Z3874,Z605,Z605⟩,⟨(R u91 Z1429 91),(R (R (R Z4842 u8 8) u72 72) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2205 108),(R (R Z5847 u112 112) u120 120),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2981 121),Z7113,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z776,(R Z4164 u112 112),Z776,Z776⟩,⟨(R u27 Z1559 27),Z5089,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2386,(R (R Z6081 u6 6) u70 70),Z2386,Z2386⟩,⟨Z3210,Z7740,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3439,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1132 82),(R Z4596 u112 112),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1819,(R Z5414 u120 120),Z1819,Z1819⟩,⟨(R u52 Z2672 52),Z6771,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z484,Z3694,Z484,Z484⟩,⟨(R Z1331 u18 18),(R (R Z4769 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),(R Z5668 u120 120),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,⟨Z2869,(R (R Z6974 u6 6) u70 70),Z2869,Z2869⟩⟩,⟨⟨Z648,(R (R Z3986 u8 8) u72 72),Z648,Z648⟩,⟨(R Z1499 u85 85),(R (R (R Z4864 u8 8) u72 72) u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z5954 u6 6) u70 70),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R Z3100 u116 116),Z7257,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u82 Z914 82),Z4250,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1606,(R Z5131 u112 112),Z1606,Z1606⟩,⟨(R (R Z2432 u103 103) u112 112),Z6138,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3259,Z7774,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3545,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1181,(R (R Z4660 u112 112) u120 120),Z1181,Z1181⟩,⟨(R u108 Z1855 108),Z5454,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2748 u85 85),Z6855,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z511,Z3760,Z511,Z511⟩,⟨(R u91 Z1380 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2126,(R Z5735 u112 112),Z2126,Z2126⟩,⟨(R u121 Z2932 121),(R (R Z6995 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z701 80),(R (R Z4011 u8 8) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1515,(R (R (R Z4887 u8 8) u72 72) u112 112),Z1515,Z1515⟩,⟨(R u101 Z2311 101),(R (R Z6031 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3166,Z7634,Z3166,Z3166⟩⟩,⟨⟨(R u82 Z933 82),(R Z4408 u120 120),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1645,Z5180,Z1645,Z1645⟩,⟨Z2541,Z6550,Z2541,Z2541⟩,⟨Z3276,Z7834,Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3281,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),(R Z4454 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1650,(R Z5189 u120 120),Z1650,Z1650⟩,⟨(R u52 Z2555 52),Z6570,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨Z187,Z3563,Z187,Z187⟩,⟨Z1194,(R Z4670 u112 112),Z1194,Z1194⟩,⟨(R u37 Z1878 37),Z5464,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2771,Z6869,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z531 27),Z3810,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),(R (R Z4798 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2144 108),(R Z5747 u120 120),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2937 121),(R (R Z7001 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1520,(R (R Z4892 u8 8) u72 72),Z1520,Z1520⟩,⟨(R u101 Z2322 101),(R (R Z6036 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,Z7647,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z1009 52),Z4510,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1735 u38 38),(R Z5336 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2641 u116 116),Z6688,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z347 u72 72),Z3614,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1216,(R Z4716 u120 120),Z1216,Z1216⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5528 u120 120),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2804,(R (R Z6898 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨(R Z589 u44 44),Z3841,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1402 27),(R (R Z4823 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2168,Z5776,Z2168,Z2168⟩,⟨(R u57 Z2954 57),(R (R Z7029 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4102,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1543,(R Z5052 u120 120),Z1543,Z1543⟩,⟨Z2374,(R (R Z6066 u6 6) u70 70),Z2374,Z2374⟩,⟨Z3199,Z7688,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3385,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1060 21),Z4550,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1791,(R (R Z5399 u112 112) u120 120),Z1791,Z1791⟩,⟨(R u52 Z2659 52),Z6740,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3658,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4757 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z1973 37),(R Z5610 u112 112),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6922 u6 6) u70 70),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3881,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u21 Z1461 21),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2251 108),(R Z5853 u120 120),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7137,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4180,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1580 91),(R Z5098 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2395,(R (R Z6090 u6 6) u70 70),Z2395,Z2395⟩,⟨Z3234,Z7747,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3447,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z4614,Z1148,Z1148⟩,⟨(R u52 Z1828 52),Z5431,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6821,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z497,Z3718,Z497,Z497⟩,⟨(R u82 Z1350 82),(R (R Z4779 u8 8) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u57 Z2070 57),(R Z5691 u112 112),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2874,(R (R Z6981 u6 6) u70 70),Z2874,Z2874⟩⟩,⟨⟨Z668,(R (R Z3992 u8 8) u72 72),Z668,Z668⟩,⟨Z1504,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1504,Z1504⟩,⟨Z2276,Z5963,Z2276,Z2276⟩,⟨(R u121 Z3132 121),Z7332,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u82 Z922 82),(R Z4300 u120 120),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1628,(R Z5153 u120 120),Z1628,Z1628⟩,⟨Z2443,Z6262,Z2443,Z2443⟩,⟨Z3265,Z7794,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3285,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z970 91),Z4466,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5214,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2584,Z6596,Z2584,Z2584⟩⟩,⟨⟨Z191,Z3572,Z191,Z191⟩,⟨(R Z1198 u85 85),(R Z4680 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1883 37),Z5472,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2778 u38 38),Z6876,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3816,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2150,Z5751,Z2150,Z2150⟩,⟨(R u121 Z2941 121),(R (R Z7007 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z724,(R (R Z4030 u8 8) u72 72),Z724,Z724⟩,⟨Z1527,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1527,Z1527⟩,⟨Z2335,(R (R Z6054 u6 6) u70 70),Z2335,Z2335⟩,⟨Z3183,Z7652,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1021,Z4518,Z1021,Z1021⟩,⟨Z1755,(R Z5366 u112 112),Z1755,Z1755⟩,⟨Z2646,(R (R Z6715 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨(R Z352 u103 103),Z3620,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1225 u8 8),Z4724,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1936 101),(R Z5567 u112 112),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2813,(R (R Z6905 u6 6) u70 70),Z2813,Z2813⟩⟩,⟨⟨Z593,Z3860,Z593,Z593⟩,⟨(R u91 Z1422 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2193 u44 44),(R Z5783 u120 120),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7036 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z761,Z4130,Z761,Z761⟩,⟨Z1548,Z5072,Z1548,Z1548⟩,⟨(R Z2378 u112 112),(R (R Z6070 u6 6) u70 70),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3203,Z7700,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4570,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1811,Z5403,Z1811,Z1811⟩,⟨(R u52 Z2663 52),Z6754,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z466,Z3666,Z466,Z466⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4762 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2019,(R Z5636 u112 112),Z2019,Z2019⟩,⟨Z2862,(R (R Z6927 u6 6) u70 70),Z2862,Z2862⟩⟩,⟨⟨Z634,(R (R Z3974 u8 8) u72 72),Z634,Z634⟩,⟨Z1477,(R (R Z4856 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u108 Z2258 108),(R Z5863 u120 120),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7146,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z4210,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u91 Z1590 91),Z5116,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2404,(R (R Z6094 u6 6) u70 70),Z2404,Z2404⟩,⟨Z3245,Z7758,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1152 21),(R Z4634 u120 120),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u52 Z1837 52),Z5437,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6840,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z503,Z3743,Z503,Z503⟩,⟨Z1356,(R (R Z4784 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u121 Z2100 121),Z5705,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u52 Z2878 52),(R (R Z6986 u6 6) u70 70),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z677,(R (R Z4000 u8 8) u72 72),Z677,Z677⟩,⟨Z1508,(R (R Z4880 u8 8) u72 72),Z1508,Z1508⟩,⟨(R u37 Z2285 37),Z5996,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),Z7347,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u82 Z926 82),(R Z4356 u120 120),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R Z1632 u16 16),(R Z5165 u112 112),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6474,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3269,Z7806,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3297,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z979 91),Z4478,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5231 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2588 u116 116),Z6612,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3589,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1202,(R Z4696 u120 120),Z1202,Z1202⟩,⟨(R u101 Z1891 101),(R (R Z5490 u112 112) u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2796,(R (R Z6885 u6 6) u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z557 91),Z3821,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,(R (R Z4807 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2156 108),(R Z5757 u120 120),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2945 121),(R (R Z7013 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z742,(R (R Z4038 u8 8) u72 72),Z742,Z742⟩,⟨Z1533,(R (R Z4903 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2345,(R (R Z6058 u6 6) u70 70),Z2345,Z2345⟩,⟨Z3188,Z7661,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,Z4536,Z1032,Z1032⟩,⟨Z1762,Z5376,Z1762,Z1762⟩,⟨(R u52 Z2651 52),(R (R Z6722 u6 6) u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3637,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1229,(R (R Z4733 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u37 Z1959 37),(R Z5583 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2830,(R (R Z6909 u6 6) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z602 80),Z3866,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1426 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2198 108),(R (R Z5819 u112 112) u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2978 121),Z7109,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z766,Z4150,Z766,Z766⟩,⟨Z1553,Z5083,Z1553,Z1553⟩,⟨Z2382,(R (R Z6078 u6 6) u70 70),Z2382,Z2382⟩,⟨Z3207,Z7733,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1099 21),Z4583,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1815,Z5409,Z1815,Z1815⟩,⟨(R u52 Z2667 52),Z6759,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z478,Z3690,Z478,Z478⟩,⟨Z1307,(R (R Z4766 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5656 u112 112),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u52 Z2866 52),(R (R Z6971 u6 6) u70 70),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3980 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1495 u85 85),(R (R (R Z4861 u8 8) u72 72) u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2265 108),(R Z5871 u120 120),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3090 108),Z7182,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u82 Z910 82),Z4234,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1597 91),Z5125,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2427,(R (R Z6100 u6 6) u70 70),Z2427,Z2427⟩,⟨Z3252,Z7770,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3519,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1162 21),(R Z4652 u112 112),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z1849 108),Z5444,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2734 101),Z6848,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z508,Z3754,Z508,Z508⟩,⟨(R u27 Z1377 27),(R (R Z4789 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2112,(R Z5713 u120 120),Z2112,Z2112⟩,⟨(R u57 Z2929 57),(R (R Z6991 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4006 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1512,(R (R (R Z4884 u8 8) u72 72) u112 112),Z1512,Z1512⟩,⟨(R u101 Z2304 101),Z6028,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),Z7372,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u82 Z930 82),Z4386,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u80 Z1642 80),(R Z5177 u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2525 121),Z6536,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3273,Z7815,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3313 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z4498 u120 120),Z989,Z989⟩,⟨Z1712,Z5317,Z1712,Z1712⟩,⟨(R u52 Z2604 52),Z6626,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3598,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1208,(R Z4710 u120 120),Z1208,Z1208⟩,⟨(R u101 Z1899 101),(R Z5503 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2800 u120 120),(R (R Z6892 u6 6) u70 70),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z567,Z3825,Z567,Z567⟩,⟨(R u27 Z1398 27),(R (R Z4812 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2160,(R (R Z5770 u112 112) u120 120),Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R (R Z7024 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4048 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1539,(R Z4975 u120 120),Z1539,Z1539⟩,⟨(R Z2353 u38 38),(R (R Z6062 u6 6) u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3195,Z7675,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1046 21),Z4542,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1786,Z5381,Z1786,Z1786⟩,⟨(R u52 Z2655 52),(R (R Z6728 u6 6) u70 70),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1249 u120 120),(R (R Z4752 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z1969 37),(R Z5601 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,(R (R Z6915 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u108 Z606 108),Z3875,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1430 91),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2207,(R (R Z5848 u112 112) u120 120),Z2207,Z2207⟩,⟨(R u121 Z2982 121),Z7115,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4168,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u27 Z1560 27),Z5090,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2388,(R (R Z6082 u6 6) u70 70),Z2388,Z2388⟩,⟨Z3211,Z7742,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3441,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1134 82),Z4600,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u52 Z1821 52),Z5415,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2673 52),Z6773,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z488,Z3696,Z488,Z488⟩,⟨(R u82 Z1344 82),(R (R Z4772 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z5674,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u52 Z2870 52),(R (R Z6976 u6 6) u70 70),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z650,(R (R Z3987 u8 8) u72 72),Z650,Z650⟩,⟨Z1500,(R (R Z4865 u8 8) u72 72),Z1500,Z1500⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z5955 u6 6) u70 70),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3105,Z7267,Z3105,Z3105⟩⟩,⟨⟨(R u82 Z916 82),Z4252,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1608,Z5136,Z1608,Z1608⟩,⟨(R (R Z2433 u103 103) u112 112),Z6162,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3260,Z7775,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z175,Z3546,Z175,Z175⟩,⟨Z1182,(R Z4662 u112 112),Z1182,Z1182⟩,⟨Z1857,(R Z5457 u112 112),Z1857,Z1857⟩,⟨Z2753,Z6857,Z2753,Z2753⟩⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,⟨(R u91 Z1381 91),(R (R Z4794 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2134,(R Z5736 u112 112),Z2134,Z2134⟩,⟨(R u121 Z2933 121),(R (R Z6996 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z703,(R (R Z4012 u8 8) u72 72),Z703,Z703⟩,⟨Z1516,(R (R (R Z4888 u8 8) u72 72) u112 112),Z1516,Z1516⟩,⟨(R u101 Z2313 101),(R (R Z6032 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3172,Z7637,Z3172,Z3172⟩⟩,⟨⟨(R u82 Z934 82),Z4412,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u80 Z1646 80),(R Z5183 u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2542 52),Z6558,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3277,Z7835,Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3282,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z954 27),(R Z4455 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u80 Z1651 80),Z5190,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2573,Z6572,Z2573,Z2573⟩⟩,⟨⟨(R Z188 u72 72),Z3564,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1195 u85 85),(R Z4672 u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1879 37),Z5468,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2774 u38 38),Z6872,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3811,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),(R (R Z4799 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2145 108),(R Z5748 u120 120),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2938 121),(R (R Z7003 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4026 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1522,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1522,Z1522⟩,⟨Z2325,(R (R Z6038 u6 6) u70 70),Z2325,Z2325⟩,⟨Z3180,Z7649,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1010 u18 18),Z4512,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1737 u38 38),Z5342,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2642 u116 116),Z6712,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3615,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1219,(R Z4718 u120 120),Z1219,Z1219⟩,⟨(R u101 Z1932 101),(R Z5535 u112 112),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2805 u120 120),(R (R Z6899 u6 6) u70 70),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3854,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),(R (R Z4824 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2170,(R Z5779 u120 120),Z2170,Z2170⟩,⟨(R u57 Z2955 57),(R (R Z7030 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4106 u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1545,(R Z5053 u120 120),Z1545,Z1545⟩,⟨Z2375,(R (R Z6067 u6 6) u70 70),Z2375,Z2375⟩,⟨Z3200,Z7691,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3386,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4552,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1799,(R Z5400 u112 112),Z1799,Z1799⟩,⟨(R u52 Z2660 52),Z6743,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z455,Z3661,Z455,Z455⟩,⟨Z1254,(R (R Z4758 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u37 Z1974 37),Z5612,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2858 u103 103),(R (R Z6923 u6 6) u70 70),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u108 Z611 108),Z3882,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1467 21),(R (R Z4853 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2252 108),Z5854,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7139,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z4182,(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u91 Z1584 91),Z5100,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2398,(R (R Z6091 u6 6) u70 70),Z2398,Z2398⟩,⟨Z3239,Z7754,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3449,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1149 21),Z4618,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u52 Z1830 52),Z5432,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u37 Z2712 37),Z6823,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z498,Z3719,Z498,Z498⟩,⟨(R u82 Z1351 82),(R (R Z4781 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u57 Z2076 57),Z5695,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2875,(R (R Z6982 u6 6) u70 70),Z2875,Z2875⟩⟩,⟨⟨Z669,(R (R Z3995 u8 8) u72 72),Z669,Z669⟩,⟨Z1505,(R (R Z4874 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u37 Z2278 37),Z5966,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3136 121),Z7335,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u82 Z923 82),Z4304,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R Z1629 u16 16),Z5154,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2449,Z6276,Z2449,Z2449⟩,⟨Z3266,Z7795,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3290,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z4468,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5215 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u82 Z2585 82),Z6600,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R Z192 u72 72),Z3574,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1199,Z4684,Z1199,Z1199⟩,⟨(R u37 Z1885 37),Z5473,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2779 u38 38),Z6877,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3817,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),(R (R Z4803 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2152,Z5752,Z2152,Z2152⟩,⟨(R u121 Z2942 121),(R (R Z7008 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z735,(R (R Z4032 u8 8) u72 72),Z735,Z735⟩,⟨Z1528,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1528,Z1528⟩,⟨Z2339,(R (R Z6055 u6 6) u70 70),Z2339,Z2339⟩,⟨Z3184,Z7654,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1026 82),Z4522,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1759,(R Z5369 u120 120),Z1759,Z1759⟩,⟨(R u52 Z2648 52),(R (R Z6719 u6 6) u70 70),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z406,Z3632,Z406,Z406⟩,⟨(R Z1226 u8 8),Z4726,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1937 101),(R (R Z5568 u112 112) u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2824,(R (R Z6906 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u108 Z595 108),Z3861,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1423 91),(R (R (R Z4831 u8 8) u72 72) u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2194 u44 44),(R Z5784 u120 120),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2975 121),Z7059,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z763,Z4132,Z763,Z763⟩,⟨Z1550,Z5073,Z1550,Z1550⟩,⟨(R Z2379 u112 112),(R (R Z6071 u6 6) u70 70),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3204,Z7702,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4574 u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1812 u103 103),(R Z5404 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u52 Z2664 52),Z6755,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z471,Z3668,Z471,Z471⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4763 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2032 u38 38),(R Z5647 u120 120),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2863,(R (R Z6929 u6 6) u70 70),Z2863,Z2863⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3976 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1483,(R (R Z4857 u8 8) u72 72),Z1483,Z1483⟩,⟨(R u108 Z2259 108),(R Z5865 u120 120),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7164,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z4214,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u91 Z1591 91),(R Z5120 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2406,(R (R Z6095 u6 6) u70 70),Z2406,Z2406⟩,⟨Z3246,Z7760,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z139,Z3467,Z139,Z139⟩,⟨Z1154,Z4642,Z1154,Z1154⟩,⟨(R Z1840 u44 44),(R Z5439 u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6842,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z504,Z3746,Z504,Z504⟩,⟨(R u27 Z1363 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2102 121),Z5708,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2879,(R (R Z6987 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z678,(R (R Z4002 u8 8) u72 72),Z678,Z678⟩,⟨Z1509,(R (R Z4881 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u37 Z2290 37),Z5998,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3143 121),Z7365,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u82 Z927 82),Z4360,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u80 Z1635 80),Z5171,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2490 57),Z6488,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3270,Z7807,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3303,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z4480,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5282,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,Z6618,Z2594,Z2594⟩⟩,⟨⟨Z300,Z3591,Z300,Z300⟩,⟨Z1203,Z4700,Z1203,Z1203⟩,⟨(R u101 Z1892 101),(R Z5492 u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,(R (R Z6889 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z558 91),Z3822,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2157 108),Z5758,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2946,(R (R Z7014 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z744,(R (R Z4040 u8 8) u72 72),Z744,Z744⟩,⟨Z1536,Z4906,Z1536,Z1536⟩,⟨Z2348,(R (R Z6059 u6 6) u70 70),Z2348,Z2348⟩,⟨Z3192,Z7662,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨(R Z1040 u116 116),(R Z4538 u120 120),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1763,Z5377,Z1763,Z1763⟩,⟨(R u52 Z2652 52),(R (R Z6723 u6 6) u70 70),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3639,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1232,(R (R (R Z4744 u8 8) u72 72) u112 112),Z1232,Z1232⟩,⟨(R u37 Z1960 37),Z5587,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2831,(R (R Z6911 u6 6) u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z603 80),Z3868,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1427 91),(R (R Z4839 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2201 108),(R (R Z5839 u112 112) u120 120),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2979 121),Z7110,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z768,Z4152,Z768,Z768⟩,⟨(R u27 Z1554 27),(R Z5084 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2383,(R (R Z6079 u6 6) u70 70),Z2383,Z2383⟩,⟨Z3208,Z7735,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1104 21),Z4586,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1817 u103 103),(R Z5412 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 Z2668 52),Z6761,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z480,Z3691,Z480,Z480⟩,⟨(R Z1329 u18 18),(R (R Z4767 u8 8) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5659 u120 120),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2867,(R (R Z6972 u6 6) u70 70),Z2867,Z2867⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z3982 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1496,(R (R Z4862 u8 8) u72 72),Z1496,Z1496⟩,⟨(R u108 Z2269 108),Z5907,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3094 108),Z7232,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u82 Z911 82),(R Z4238 u120 120),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1598 91),Z5127,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2429 u103 103) u112 112),Z6122,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3257,Z7771,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3524,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1164 21),(R (R Z4658 u112 112) u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1851,Z5448,Z1851,Z1851⟩,⟨(R u101 Z2738 101),Z6850,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z509,Z3756,Z509,Z509⟩,⟨(R u91 Z1378 91),(R (R Z4791 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2117,(R Z5732 u112 112),Z2117,Z2117⟩,⟨(R u121 Z2930 121),(R (R Z6992 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z698 80),(R (R Z4008 u8 8) u72 72),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1513,(R (R (R (R Z4885 u8 8) u72 72) u112 112) u120 120),Z1513,Z1513⟩,⟨(R u101 Z2307 101),(R (R Z6029 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,Z7376,Z3155,Z3155⟩⟩,⟨⟨(R u82 Z931 82),Z4390,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1643,Z5178,Z1643,Z1643⟩,⟨(R u121 Z2529 121),Z6538,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3274,Z7816,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3314 u112 112) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z999 52),(R Z4500 u120 120),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1726,Z5318,Z1726,Z1726⟩,⟨Z2632,Z6628,Z2632,Z2632⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3602,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1210,(R Z4712 u120 120),Z1210,Z1210⟩,⟨(R u101 Z1901 101),(R Z5504 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2801 u120 120),(R (R Z6893 u6 6) u70 70),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,⟨(R u27 Z1399 27),(R (R Z4814 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2161,(R Z5772 u112 112),Z2161,Z2161⟩,⟨(R u57 Z2950 57),(R (R Z7025 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4070,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1540,(R Z5017 u120 120),Z1540,Z1540⟩,⟨(R Z2354 u38 38),(R (R Z6063 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,Z7676,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1051 21),Z4544,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1787,(R Z5386 u120 120),Z1787,Z1787⟩,⟨(R u52 Z2656 52),(R (R Z6729 u6 6) u70 70),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3645,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4753 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z1970 37),(R Z5604 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z6916 u6 6) u70 70),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u108 Z607 108),Z3876,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1446,(R (R Z4846 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2209,(R (R Z5849 u112 112) u120 120),Z2209,Z2209⟩,⟨Z2998,Z7119,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z806 80),(R Z4174 u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1565 27),Z5091,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2389,(R (R Z6083 u6 6) u70 70),Z2389,Z2389⟩,⟨Z3219,Z7743,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3443,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,Z4602,Z1136,Z1136⟩,⟨Z1822,Z5416,Z1822,Z1822⟩,⟨Z2700,Z6776,Z2700,Z2700⟩⟩,⟨⟨Z491,Z3708,Z491,Z491⟩,⟨Z1345,(R (R Z4774 u8 8) u72 72),Z1345,Z1345⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z5675,(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R u52 Z2871 52),(R (R Z6977 u6 6) u70 70),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z656,(R (R Z3988 u8 8) u72 72),Z656,Z656⟩,⟨Z1501,(R (R Z4866 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u108 Z2273 108),(R (R Z5956 u6 6) u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3106 57),Z7270,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u82 Z918 82),Z4274,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1617,(R Z5141 u112 112),Z1617,Z1617⟩,⟨(R Z2434 u103 103),Z6168,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3262,Z7785,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z176,Z3547,Z176,Z176⟩,⟨Z1183,(R Z4664 u112 112),Z1183,Z1183⟩,⟨(R u108 Z1859 108),Z5458,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2760,Z6858,Z2760,Z2760⟩⟩,⟨⟨(R u27 Z518 27),Z3764,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2135,(R Z5737 u112 112),Z2135,Z2135⟩,⟨(R u121 Z2934 121),(R (R Z6998 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z704,(R (R Z4016 u8 8) u72 72),Z704,Z704⟩,⟨Z1517,(R (R Z4889 u8 8) u72 72),Z1517,Z1517⟩,⟨(R u101 Z2316 101),(R (R Z6033 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3173,Z7638,Z3173,Z3173⟩⟩,⟨⟨(R u82 Z935 82),Z4426,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1647,Z5184,Z1647,Z1647⟩,⟨(R u52 Z2544 52),Z6562,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3278,Z7836,Z3278,Z3278⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43146 ok43146)
