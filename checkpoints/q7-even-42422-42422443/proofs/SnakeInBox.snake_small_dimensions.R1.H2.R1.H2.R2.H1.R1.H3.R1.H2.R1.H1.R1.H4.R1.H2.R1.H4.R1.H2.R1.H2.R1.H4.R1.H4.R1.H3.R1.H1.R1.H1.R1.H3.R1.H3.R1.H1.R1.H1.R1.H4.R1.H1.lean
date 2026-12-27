import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s39612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106302) (lf 130852890460196) (lf 57349)) (node (lf 88255274414894044227608580) (lf 1035944472192270420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472885) (lf 9298275998224501112872) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313249) (lf 98417297195044) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 106507) (lf 3490079) (lf 846761399320805402) (lf 106507)) (node (lf 128655344107682) (lf 7896017195049270280216) (lf 128655344107682) (lf 128655344107682)) (node (lf 9445602264933595545760) (lf 8265006138411358617658) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449960547) (lf 630578721601978376) (lf 7449960547) (lf 7449960547))) (node (node (lf 88520954929289) (lf 3260753) (lf 792723699739787300) (lf 88520954929289)) (node (lf 1369129474381430824) (lf 1080956280014962716) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5839167571) (lf 1117024663345496150) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347121) (lf 74773770665992) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805829783) (lf 1008889885857349643) (lf 1153030364848586822) (lf 10805829783)) (node (lf 4362543157) (lf 9150539910550412492830) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 135799081926668) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523833451) (lf 792710507210866700) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1335429) (lf 14167680482238421270592) (lf 129754989428796) (lf 1335429)) (node (lf 1368103) (lf 1144052853481914492) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 8265096202707324796972) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 135802974240838) (lf 15772459235) (lf 15772459235))) (node (node (lf 11745239175) (lf 3440943) (lf 999883786651680794) (lf 11745239175)) (node (lf 12685025453) (lf 1008916277895102488) (lf 12685025453) (lf 12685025453)) (node (lf 125358017413252) (lf 8486457142587358347328) (lf 125358017413252) (lf 125358017413252)) (node (lf 1639378441399517284) (lf 140746616209416) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 87421711769747) (lf 3514795) (lf 1062939679261327396) (lf 87421711769747)) (node (lf 132504104607889) (lf 8264952078723155656732) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376054855) (lf 9298276032309361573990) (lf 6376054855) (lf 6376054855)) (node (lf 2023603) (lf 9445804897225986129928) (lf 2023603) (lf 2023603))) (node (node (lf 35736342732825) (lf 138554572243011) (lf 1062970465587003472) (lf 35736342732825)) (node (lf 16711622825) (lf 6641611585233067819048) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 12013797408) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727732019261) (lf 999876089399083020) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1543577607) (lf 141303419248833) (lf 122060555403356) (lf 1543577607)) (node (lf 57727649128487) (lf 8412426949922274918424) (lf 57727649128487) (lf 57727649128487)) (node (lf 17114325151) (lf 9150422825756193669166) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 16576741456) (lf 16443613413) (lf 16443613413))) (node (node (lf 97317584773261) (lf 3424567) (lf 7305757417884556427296) (lf 97317584773261)) (node (lf 130304812884133) (lf 9371909843336049639448) (lf 130304812884133) (lf 130304812884133)) (node (lf 126458200121478) (lf 1144046259633373248) (lf 126458200121478) (lf 126458200121478)) (node (lf 9298240007368016167116) (lf 8191075019440519381000) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 33537051025421) (lf 3260781) (lf 891809490222497840) (lf 33537051025421)) (node (lf 1482805) (lf 131954818383900) (lf 1482805) (lf 1482805)) (node (lf 8120967255) (lf 846751500763291656) (lf 8120967255) (lf 8120967255)) (node (lf 16712114405) (lf 6493947545257412608012) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223381137) (lf 1134992877669023772) (lf 9445732885811436437596) (lf 88521223381137)) (node (lf 35738222026797) (lf 1080969474959999016) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664186958) (lf 15839158380) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719037) (lf 1152998479011577868) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1188963496369373188) (lf 3293449) (lf 8707583863400931000346) (lf 1188963496369373188)) (node (lf 6789194545579406164104) (lf 9150341748868272947224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744829) (lf 1080966177230372916) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720846502) (lf 122057804021854) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10671562903) (lf 3522881) (lf 8191345248612301635616) (lf 10671562903)) (node (lf 131404458762415) (lf 9372080980121890029592) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679501) (lf 1117019164847833190) (lf 1679501) (lf 1679501)) (node (lf 140203907735787) (lf 792708308187611144) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 121508719763613) (lf 3375485) (lf 1062946276331290672) (lf 121508719763613)) (node (lf 1515699) (lf 8264898036627138740254) (lf 1515699) (lf 1515699)) (node (lf 8255168603) (lf 12013633548) (lf 8255168603) (lf 8255168603)) (node (lf 2023639) (lf 720652913172807692) (lf 2023639) (lf 2023639))) (node (node (lf 1335331) (lf 864793392700719162) (lf 1335331) (lf 1335331)) (node (lf 68723570810925) (lf 8486466136592473571368) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 891811143248035872) (lf 1843297) (lf 1843297)) (node (lf 70927023726687) (lf 103364830920736) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 548869) (lf 2105473) (lf 11811815472) (lf 548869)) (node (lf 99517413531813) (lf 131955757809750) (lf 99517413531813) (lf 99517413531813)) (node (lf 103915996946589) (lf 8264952087519248678956) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010214945) (lf 1062947929356861476) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 1206988890263601156) (lf 3277089) (lf 8707755000186771390490) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 1080962876816392216) (lf 26941055082509) (lf 26941055082509)) (node (lf 581699) (lf 8486511182484352008250) (lf 581699) (lf 581699)) (node (lf 15906726115) (lf 84671522357256) (lf 15906726115) (lf 15906726115))) (node (node (lf 101165808427158) (lf 3473755) (lf 8781442902787499622436) (lf 101165808427158)) (node (lf 132503030849705) (lf 6641602571436743295004) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602707) (lf 1080990369439334496) (lf 14698602707) (lf 14698602707)) (node (lf 140753663541424) (lf 8191345235418162102280) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10671579287) (lf 131952670171176) (lf 8781641079862801956934) (lf 10671579287)) (node (lf 4362543145) (lf 1080987066475216926) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 1112510063635562508) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114833147) (lf 8117414146134136815628) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 89070240841860) (lf 141304358969585) (lf 120959567364166) (lf 89070240841860)) (node (lf 6912598055) (lf 6420169582758764707864) (lf 6912598055) (lf 6912598055)) (node (lf 4228243487) (lf 9150548925446248644652) (lf 4228243487) (lf 4228243487)) (node (lf 15772442787) (lf 1112518863621029958) (lf 15772442787) (lf 15772442787))) (node (node (lf 10604380294) (lf 3211569) (lf 6936714450018637217824) (lf 10604380294)) (node (lf 11611185293) (lf 1144024266716463128) (lf 11611185293) (lf 11611185293)) (node (lf 56630687948871) (lf 1080981571198697536) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441399468076) (lf 6936669400828223897608) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 102815008776339) (lf 3457383) (lf 8707854084876131860516) (lf 102815008776339)) (node (lf 8855301943827497320592) (lf 7084387479601361141788) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 9372081032898448162936) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 96766418878476) (lf 1859795) (lf 1859795))) (node (node (lf 10625756950164884652056) (lf 109961364504600) (lf 1062971565098647632) (lf 10625756950164884652056)) (node (lf 34638710399003) (lf 900818892795314216) (lf 34638710399003) (lf 34638710399003)) (node (lf 9298167940976811344076) (lf 16577232932) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727329366109) (lf 1152998479011381260) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4765048839) (lf 9482770506746634698944) (lf 14899019870) (lf 4765048839)) (node (lf 57728185999397) (lf 9297870665461944008728) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738222010417) (lf 1008916279371497518) (lf 35738222010417) (lf 35738222010417)) (node (lf 1099008066820260004) (lf 135805524607056) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1812127763) (lf 3359035) (lf 891800692518862880) (lf 1812127763)) (node (lf 1433647) (lf 9298167903037351002136) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 131955624050772) (lf 876623) (lf 876623)) (node (lf 9298226494919463764140) (lf 6493992579054663139336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51129505521677) (lf 3309935) (lf 999895880608383024) (lf 51129505521677)) (node (lf 11363716797751741530148) (lf 1080987066340999196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510256153) (lf 891811141637423112) (lf 6510256153) (lf 6510256153)) (node (lf 16980549845) (lf 8117261023746805940236) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863938193) (lf 1008898685172187176) (lf 8781713149551467921500) (lf 123705863938193)) (node (lf 33539064504349) (lf 1026930677478359080) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862875) (lf 16577839214) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527069) (lf 90170288537626) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1188972293469052932) (lf 3244301) (lf 738675006653104154) (lf 1188972293469052932)) (node (lf 828759099802173576) (lf 7895981166252251250712) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115557171377) (lf 7896071253637961613364) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 135805658841192) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429642899) (lf 3227975) (lf 9445723845626832846880) (lf 14429642899)) (node (lf 16040583343) (lf 8264852999531353325596) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 8265105231896812109908) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 8191201120230085984264) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 990895282853224602) (lf 3539325) (lf 8191246184813662093372) (lf 990895282853224602)) (node (lf 2023609) (lf 9150368773764572102686) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 1112477078286237708) (lf 14832853203) (lf 14832853203)) (node (lf 8121032761) (lf 6493992581253686394892) (lf 8121032761) (lf 8121032761))) (node (node (lf 15235063971) (lf 963875883037933632) (lf 15235063971) (lf 15235063971)) (node (lf 95509714830349899516968988) (lf 8486511172588747358248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051105) (lf 87968916832288) (lf 53332690051105) (lf 53332690051105)) (node (lf 115457138711704186634616894) (lf 122056528871456) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548871) (lf 70927023808609) (lf 129754184122416) (lf 548871)) (node (lf 125905424130181) (lf 1135030261064368224) (lf 125905424130181) (lf 125905424130181)) (node (lf 7084401006900703232156) (lf 1080966176693501996) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345474209) (lf 891811144321777712) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 112710479126669) (lf 3227941) (lf 84669375315994) (lf 112710479126669)) (node (lf 59926672416781) (lf 8412553050711841521688) (lf 59926672416781) (lf 59926672416781)) (node (lf 15369609417) (lf 9150620990736868098106) (lf 15369609417) (lf 15369609417)) (node (lf 16846282987) (lf 103363220307976) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269787) (lf 3277149) (lf 8781496945983028166692) (lf 1269787)) (node (lf 97318390276241) (lf 8486276978811053899804) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 1144046261780856928) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 9445723832432693313544) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966841503) (lf 123158724870211) (lf 8781650087062056714310) (lf 14966841503)) (node (lf 12953526453) (lf 9298194927933650157598) (lf 12953526453) (lf 12953526453)) (node (lf 123709890978005) (lf 98415686778892) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 891789697402585100) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483134469) (lf 141304358772929) (lf 130855172161606) (lf 2483134469)) (node (lf 15503532199) (lf 8264843990133075312664) (lf 15503532199) (lf 15503532199)) (node (lf 12953575599) (lf 9298167914032467279916) (lf 12953575599) (lf 12953575599)) (node (lf 57731139264549) (lf 120958292295760) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 9731940489) (lf 3375413) (lf 8707601881097975398432) (lf 9731940489)) (node (lf 15906218125) (lf 9150539907251877609496) (lf 15906218125) (lf 15906218125)) (node (lf 12027736546106338197510) (lf 1080987068756918336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091621) (lf 8191047997842755108872) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 981871590655615122) (lf 3228009) (lf 8781650068370359042084) (lf 981871590655615122)) (node (lf 434227) (lf 8265006121918684200988) (lf 434227) (lf 434227)) (node (lf 1108007568553951430) (lf 16577003528) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 120955675049996) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357631641) (lf 756690508969213980) (lf 130849266532432) (lf 88521357631641)) (node (lf 12685107355) (lf 7084387486198430908456) (lf 12685107355) (lf 12685107355)) (node (lf 9298154428528259072156) (lf 13289021510) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768237) (lf 8781641047976964751372) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 15972810856) (lf 13355786375)) (node (lf 57727649128457) (lf 7084306412609045069848) (lf 57727649128457) (lf 57727649128457)) (node (lf 35737953509409) (lf 8486511175887282241582) (lf 35737953509409) (lf 35737953509409)) (node (lf 57731273252903) (lf 140749501890640) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 945853788618670227) (lf 3178813) (lf 8781541979780278698016) (lf 945853788618670227)) (node (lf 11142328850567662002214) (lf 1080990364607496216) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 745483) (lf 131955758268502) (lf 745483) (lf 745483)) (node (lf 61030076833839) (lf 8117306057544056471560) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88521223397517) (lf 3424627) (lf 8191345257408394657840) (lf 88521223397517)) (node (lf 9002857885867424759972) (lf 9150611967044938924060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054145634328) (lf 990890333439754248) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443416757) (lf 8781343810401557757964) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454617) (lf 837764098355052588) (lf 1153043558988316766) (lf 123708011454617)) (node (lf 68723570860061) (lf 1144024267790204968) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 792718204798894106) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131228) (lf 10335420442) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 92919001391241) (lf 3277079) (lf 8781388854094412939290) (lf 92919001391241)) (node (lf 15772016813) (lf 9297933715856727310360) (lf 15772016813) (lf 15772016813)) (node (lf 141300197728433) (lf 1008916279774150708) (lf 141300197728433) (lf 141300197728433)) (node (lf 1621361843598311524) (lf 5903588682303826657288) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1253401) (lf 3162443) (lf 9445732852826087604256) (lf 1253401)) (node (lf 1450033) (lf 6346436651858344083484) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 9150593983432754987092) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788374758) (lf 8117459179931387346952) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1302559) (lf 3441023) (lf 990895279094595644) (lf 1302559)) (node (lf 1564839) (lf 8412526032412612132894) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 1112485874379390988) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 8117306059743079727116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29140078370853) (lf 1135012668878323776) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665325) (lf 9371954888128416448552) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329681) (lf 990879886938439712) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358985951) (lf 96768029491236) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 548899) (lf 70926889590849) (lf 12617121852) (lf 548899)) (node (lf 8412490009117514285188) (lf 138554572406908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808193998979228) (lf 9298023798844391161900) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589668512) (lf 135801497845808) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 918828891648401540) (lf 3375405) (lf 8191345245313766752282) (lf 918828891648401540)) (node (lf 59927477723149) (lf 7896071238244798824472) (lf 59927477723149) (lf 59927477723149)) (node (lf 15369576581) (lf 1117002671636545600) (lf 15369576581) (lf 15369576581)) (node (lf 1941613) (lf 122054918258696) (lf 1941613) (lf 1941613))) (node (node (lf 85232590831888008332066826) (lf 3211615) (lf 8707755005684329529380) (lf 85232590831888008332066826)) (node (lf 132503030833297) (lf 1080959578549895196) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443482325) (lf 1080990369707769956) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 9445732839631948070920) (lf 2007251) (lf 2007251))) (node (node (lf 35736342749213) (lf 131956428505099) (lf 9445795924111591833670) (lf 35736342749213)) (node (lf 12953526441) (lf 8264916056523206393896) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 1071933684510515212) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846119099) (lf 8707754992490189996044) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074117765) (lf 141304224686305) (lf 852048) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 6198817661073102192664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819325087) (lf 1135039059036438572) (lf 12819325087) (lf 12819325087)) (node (lf 13134604255219359170596) (lf 135804584968272) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 11879456905) (lf 3506485) (lf 8117360113933724549152) (lf 11879456905)) (node (lf 103915728511117) (lf 8412679151501408124952) (lf 103915728511117) (lf 103915728511117)) (node (lf 126458200129735) (lf 1080990367291850816) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507057627309) (lf 6936696422425988169736) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1286173) (lf 3539307) (lf 8707709976285125509168) (lf 1286173)) (node (lf 1482931) (lf 9298023790048298139676) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 806234502379896840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 130851279847436) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357598865) (lf 954848892573876252) (lf 1153052355081388112) (lf 88521357598865)) (node (lf 16845856923) (lf 900825489865179176) (lf 16845856923) (lf 16845856923)) (node (lf 53332690001951) (lf 974928) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180221) (lf 8781650055176219508748) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355901063) (lf 3178761) (lf 7305631313796454940698) (lf 13355901063)) (node (lf 92919941079177) (lf 8264898033328603856920) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241696) (lf 9150620984139798331438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108203214782563297027211302) (lf 999920071542030428) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2080563219) (lf 3375425) (lf 87967910199328) (lf 2080563219)) (node (lf 1450159) (lf 1135039057694261272) (lf 1450159) (lf 1450159)) (node (lf 1925339) (lf 1117015866312949856) (lf 1925339) (lf 1925339)) (node (lf 13503516619794991923246) (lf 7305703361494888349704) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 121506572230797) (lf 3424633) (lf 9445723854422925869104) (lf 121506572230797)) (node (lf 516153) (lf 1117024659453181980) (lf 516153) (lf 516153)) (node (lf 6376104027) (lf 135798813687816) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 7305631306099873546252) (lf 974935) (lf 974935))) (node (node (lf 8265006124671624773784) (lf 837768496401563700) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221912093) (lf 1080980470076440616) (lf 35738221912093) (lf 35738221912093)) (node (lf 1008928926708973726) (lf 1112497969947000858) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9335178535360133824700) (lf 129752707727386) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 6198790635083801870468) (lf 3490077) (lf 8191147086930162090010) (lf 6198790635083801870468)) (node (lf 15772115119) (lf 8264925054926368129048) (lf 15772115119) (lf 15772115119)) (node (lf 141300197695649) (lf 1080981570393391156) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 7305541231908302716936) (lf 1925227) (lf 1925227))) (node (node (lf 2214797321) (lf 3293515) (lf 8781713116566119088160) (lf 2214797321)) (node (lf 35737416605737) (lf 7822176177757792567324) (lf 35737416605737) (lf 35737416605737)) (node (lf 22549241934) (lf 9150593984532266614870) (lf 22549241934) (lf 22549241934)) (node (lf 1144045712696983726) (lf 8781541966586139164680) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86441664369572614550798358) (lf 3277185) (lf 999907975236288582) (lf 86441664369572614550798358)) (node (lf 2023591) (lf 8412553054010376405022) (lf 2023591) (lf 2023591)) (node (lf 9224371956933029675162) (lf 891789700019830796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 7305703363693911605260) (lf 8523849851) (lf 8523849851))) (node (node (lf 88253503491431971867082756) (lf 126457260146790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 9150620980841263448104) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838173) (lf 1112492473059868708) (lf 8657838173) (lf 8657838173)) (node (lf 141304358756543) (lf 120957285662756) (lf 141304358756543) (lf 141304358756543)))))) (node (node (node (node (node (lf 90117) (lf 9445881521099733975230) (lf 140748495257636) (lf 90117)) (node (lf 95119098552483) (lf 131955623592020) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557073053) (lf 9372080988917983051816) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838161) (lf 90167940087844) (lf 8657838161) (lf 8657838161))) (node (node (lf 221195) (lf 3178785) (lf 891797393983979546) (lf 221195)) (node (lf 128655344124066) (lf 8264952076524132401176) (lf 128655344124066) (lf 128655344124066)) (node (lf 9445602264933595480224) (lf 9298023806540972556346) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255299691) (lf 8707493781512778776584) (lf 8255299691) (lf 8255299691))) (node (node (lf 101715631349897) (lf 3293521) (lf 8117360116132747804708) (lf 101715631349897)) (node (lf 1369129474381414440) (lf 9150341751067296202780) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150867) (lf 1135039061855010902) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541484) (lf 1062924286098538504) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12819112095) (lf 1008889885857701912) (lf 8191345269503022563398) (lf 12819112095)) (node (lf 3825639465) (lf 9150548917749667250206) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 990868890009886732) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833435) (lf 8707655913298387664908) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1204359) (lf 141304359002361) (lf 130854501072956) (lf 1204359)) (node (lf 3154452519) (lf 5829873772398985314328) (lf 3154452519) (lf 3154452519)) (node (lf 4228341807) (lf 1080980470344876076) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 990900781685899334) (lf 15369789603) (lf 15369789603))) (node (node (lf 11745353873) (lf 3457327) (lf 8707863086577828479002) (lf 11745353873)) (node (lf 11879686285) (lf 1035937875659374616) (lf 11879686285) (lf 11879686285)) (node (lf 125358554284164) (lf 1080980471687053376) (lf 125358554284164) (lf 125358554284164)) (node (lf 1639370194860933164) (lf 5903651732698609958920) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 102815008792731) (lf 3391845) (lf 1071946878650286116) (lf 102815008792731)) (node (lf 7084346957107568115856) (lf 8486313007608072929308) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376054807) (lf 1135043461646352504) (lf 6376054807) (lf 6376054807)) (node (lf 2056419) (lf 84671790792716) (lf 2056419) (lf 2056419))) (node (node (lf 53330676293661) (lf 702645114417414168) (lf 1071977664975962192) (lf 53330676293661)) (node (lf 16711622809) (lf 8264925063722461151272) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 11006271524) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492573) (lf 76972793921548) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2617319431) (lf 9482770506747171700960) (lf 14764802140) (lf 2617319431)) (node (lf 57727112241161) (lf 8486213926217247342616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 900825490267832366) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 129749620490291) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 97317584773257) (lf 3473719) (lf 8117414157129253093408) (lf 97317584773257)) (node (lf 130303739076749) (lf 8486511163792654336024) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512009) (lf 9298276011418640646208) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007368016167084) (lf 720650714149552136) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 51129237069837) (lf 3309933) (lf 8707755012281399296048) (lf 51129237069837)) (node (lf 11363464596172608782372) (lf 1144024266984898588) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6510272537) (lf 846775145363636232) (lf 6510272537) (lf 6510272537)) (node (lf 16712114389) (lf 6936669403027247153164) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677893785) (lf 131951999713310) (lf 1062970465587101788) (lf 106113677893785)) (node (lf 35738222026781) (lf 9150449844055423057960) (lf 35738222026781) (lf 35738222026781)) (node (lf 105784551419033653416149022) (lf 16577822828) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653533) (lf 8781713105571002810380) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1188972292462395396) (lf 3326217) (lf 6493992588950267789338) (lf 1188972292462395396)) (node (lf 828759099802173604) (lf 9297915701458217795608) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 106115691323553) (lf 9150422829054728552500) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 135804585050206) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10268893319) (lf 3547567) (lf 990879885931806752) (lf 10268893319)) (node (lf 16040468655) (lf 6641539521041959993372) (lf 16040468655) (lf 16040468655)) (node (lf 15906611405) (lf 136355549610104) (lf 15906611405) (lf 15906611405)) (node (lf 132507192090799) (lf 8707655911099364409352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 121508719730829) (lf 3391869) (lf 1071953475720249392) (lf 121508719730829)) (node (lf 1564857) (lf 9150341752166807830558) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 806229005090111500) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 8707583855704349605900) (lf 2039929) (lf 2039929))) (node (node (lf 2617548835) (lf 131953878761530) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810909) (lf 1080981569588084776) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338141) (lf 1112497970349654048) (lf 6510338141) (lf 6510338141)) (node (lf 70927023595583) (lf 108862389141536) (lf 70927023595583) (lf 70927023595583))))) (node (node (node (node (lf 90119) (lf 70927023841401) (lf 120958090969136) (lf 90119)) (node (lf 95119098552453) (lf 1035951069262037088) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100905971885) (lf 1080962878158569516) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490653) (lf 1112518861339328548) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1206988891270258698) (lf 3293473) (lf 8781541976481743814682) (lf 1206988891270258698)) (node (lf 59926672416805) (lf 9150395792063801491480) (lf 59926672416805) (lf 59926672416805)) (node (lf 680003) (lf 1080987068354265146) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 87970057289736) (lf 16846266603) (lf 16846266603))) (node (node (lf 101165338640520) (lf 3490139) (lf 7305757420083579682852) (lf 101165338640520)) (node (lf 106114751783057) (lf 6862963500321660567580) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134419) (lf 9150621011627589025888) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525040) (lf 990866691792273416) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 12819095707) (lf 1008900880973979692) (lf 9445723866517553774662) (lf 12819095707)) (node (lf 4362543129) (lf 9298167906335885885470) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 999876089398845452) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 846753702739410956) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 141304358969537) (lf 122059079008326) (lf 1089541)) (node (lf 11342766243) (lf 7084252369413516525592) (lf 11342766243) (lf 11342766243)) (node (lf 8523341871) (lf 8486511174787770613804) (lf 8523341871) (lf 8523341871)) (node (lf 1053968771944571042) (lf 1071965574978715718) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 11678122118) (lf 3244337) (lf 738678305187987488) (lf 11678122118)) (node (lf 15906218149) (lf 7896161310237346398232) (lf 15906218149) (lf 15906218149)) (node (lf 56630687883271) (lf 9150548936441364922432) (lf 56630687883271) (lf 56630687883271)) (node (lf 132507057873125) (lf 7305604282303086018568) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 120409073901723) (lf 3539303) (lf 8781641061171104284708) (lf 120409073901723)) (node (lf 8855301943827497287824) (lf 1080966175619760156) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 122609976631495) (lf 806221308240166920) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 103363488743436) (lf 1859763) (lf 1859763))) (node (node (lf 10625756967207516225564) (lf 1008889889079164952) (lf 1071978764487606352) (lf 10625756967207516225564)) (node (lf 11585104751533025091634) (lf 8486313014205142695976) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8265136760400524181660) (lf 12013928496) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68726792364093) (lf 8191345237617185357836) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1122439) (lf 9482770504547611443392) (lf 129757271130206) (lf 1122439)) (node (lf 57727112224777) (lf 6346436649659320827928) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738221944865) (lf 1035937877135769646) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892455) (lf 130853897093200) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 3391803) (lf 8117459193125526880288) (lf 10403111059)) (node (lf 61026184060967) (lf 9371954879332323426328) (lf 61026184060967) (lf 61026184060967)) (node (lf 647179) (lf 1008923977697722454) (lf 647179) (lf 647179)) (node (lf 9298240007367613317292) (lf 6936714436824497684488) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 51131384602653) (lf 3482023) (lf 96764003221552) (lf 51131384602653)) (node (lf 103916265447589) (lf 9298167905236374257692) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120868889) (lf 1112497968739041288) (lf 8120868889) (lf 8120868889)) (node (lf 16980549813) (lf 8191048000041778364428) (lf 16980549813) (lf 16980549813))) (node (node (lf 123708011454621) (lf 1035920282936459304) (lf 9445795936206219739228) (lf 123708011454621)) (node (lf 68723570860085) (lf 1035937876733116456) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195679) (lf 738675004706947098) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664527037) (lf 96767358402586) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 92918464454791) (lf 3260685) (lf 8117306067439661121562) (lf 92918464454791)) (node (lf 828759099802157192) (lf 8264916047727113371672) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 106115557171361) (lf 8265006135112823734324) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498665) (lf 140749501890664) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10671546503) (lf 3260743) (lf 999887085186564128) (lf 10671546503)) (node (lf 1958063) (lf 8412426952121298173980) (lf 1958063) (lf 1958063)) (node (lf 6376005711) (lf 1080981572540874836) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 846751503716155400) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8117414157133615939724) (lf 3359103) (lf 891816087292264508) (lf 8117414157133615939724)) (node (lf 1564851) (lf 6862999530218191224862) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 806234502648332300) (lf 16846135515) (lf 16846135515)) (node (lf 113643749955258445950943288) (lf 6936714439023520940044) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1368227) (lf 1035933477075992640) (lf 1368227) (lf 1368227)) (node (lf 106115557187757) (lf 1080987067146305576) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338129) (lf 135800424103968) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711704186097745982) (lf 10738270240) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 286731) (lf 70927023808577) (lf 130853695766576) (lf 286731)) (node (lf 125906229502117) (lf 131956831551590) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401697964) (lf 9297996777246626889772) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140752589668572) (lf 1112497971423395888) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 112711552868493) (lf 3309861) (lf 1062934181703188506) (lf 112711552868493)) (node (lf 33538124849165) (lf 8486340027006813945880) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758963845) (lf 963880284305670208) (lf 13758963845) (lf 13758963845)) (node (lf 1958123) (lf 108860778528776) (lf 1958123) (lf 1958123))) (node (node (lf 32437673631771) (lf 3293533) (lf 891802891542118436) (lf 32437673631771)) (node (lf 132503030833321) (lf 1080958479038251036) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241820755) (lf 9298276029010826690656) (lf 6241820755) (lf 6241820755)) (node (lf 2023669) (lf 999873891047030792) (lf 2023669) (lf 2023669))) (node (node (lf 8191210140627843104918) (lf 16107765771) (lf 1062958370959196230) (lf 8191210140627843104918)) (node (lf 12416622761) (lf 9298275992726942973982) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218715) (lf 135799082123276) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 8117459182130410602508) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 9463472261) (lf 141304224751857) (lf 140750776959046) (lf 9463472261)) (node (lf 15503515811) (lf 8486204919017992585240) (lf 15503515811) (lf 15503515811)) (node (lf 12953575583) (lf 8486529189186280128556) (lf 12953575583) (lf 12953575583)) (node (lf 64328745951333) (lf 120954265763920) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 10805715085) (lf 3391797) (lf 8781388857392947822624) (lf 10805715085)) (node (lf 103915728511141) (lf 9298113859841822457880) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 9150593972437638709312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057823917) (lf 693629116385280008) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 981886983952629915) (lf 3309929) (lf 9445732855025110859812) (lf 981886983952629915)) (node (lf 483379) (lf 8486367050803601473564) (lf 483379) (lf 483379)) (node (lf 1108007568553951382) (lf 806229004821676040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 122055186694156) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357631633) (lf 810733704497758236) (lf 140746079141968) (lf 88521357631633)) (node (lf 16845873339) (lf 8264979106917989695528) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976408625308) (lf 16577511494) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768221) (lf 9445723834631716569100) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1237127) (lf 3514795) (lf 130857722298476) (lf 1237127)) (node (lf 57728185999369) (lf 900812294651707416) (lf 57728185999369) (lf 57728185999369)) (node (lf 70922862469153) (lf 1080987067548958766) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563847118798886) (lf 140746079264848) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2080579607) (lf 3277117) (lf 9445624766435030515744) (lf 2080579607)) (node (lf 1360147564766552102) (lf 9150620972045170425880) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 12175328519692063621130) (lf 1117010368754810966) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438324271) (lf 8191093033839028895752) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 103914654638235) (lf 3506547) (lf 990888682024828976) (lf 103914654638235)) (node (lf 1098981675520925874) (lf 1080990364875931676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549304248956272664) (lf 1112510063367127048) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 991351) (lf 6051252709085342334988) (lf 991351) (lf 991351))) (node (node (lf 123708011454609) (lf 864785696119324716) (lf 8781713150650979549278) (lf 123708011454609)) (node (lf 35738221977645) (lf 7896161319033439420456) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245099679) (lf 1112485875318915098) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131196) (lf 120956614574106) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 110511187435657) (lf 3490073) (lf 9445471640749164757018) (lf 110511187435657)) (node (lf 12550774947) (lf 6862972505321892069400) (lf 12550774947) (lf 12550774947)) (node (lf 141300197728417) (lf 1035937877538422836) (lf 141300197728417) (lf 141300197728417)) (node (lf 1621353597059760168) (lf 6051162634893771505672) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 18143619768329) (lf 3195211) (lf 1062937480238268448) (lf 18143619768329)) (node (lf 26941189365801) (lf 6641584557038233780252) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 1117024663211278420) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796782) (lf 8191246156226359771144) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 34636831121435) (lf 3473791) (lf 8781641074365243818044) (lf 34636831121435)) (node (lf 1564823) (lf 9150395795362336374814) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 1112492471449255948) (lf 14967070875) (lf 14967070875)) (node (lf 136905708437688) (lf 8191093036038052151308) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 55528357437477) (lf 1144019868133081152) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665309) (lf 1080989266169593896) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332689952801) (lf 999897534305124384) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358985919) (lf 103365099356196) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889394241) (lf 120958896275516) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 139654084034686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592315) (lf 1035937877001551916) (lf 4362592315) (lf 4362592315)) (node (lf 140752589652128) (lf 1112511165563125808) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 918828892453732493) (lf 3457325) (lf 990876587396923418) (lf 918828892453732493)) (node (lf 11068532865974057410596) (lf 8265006119719660945432) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 15369674885) (lf 1144024269400817728) (lf 15369674885) (lf 15369674885)) (node (lf 59930565189677) (lf 9127657480) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 85232590957989897477251082) (lf 3244383) (lf 8781541981979301953572) (lf 85232590957989897477251082)) (node (lf 106114751733905) (lf 6862999529118679597084) (lf 106114751733905) (lf 106114751733905)) (node (lf 134155184283858) (lf 9150621013826612281444) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007219) (lf 1062924286098735112) (lf 2007219) (lf 2007219))) (node (node (lf 53328528793629) (lf 131956428505155) (lf 9445804931310846591046) (lf 53328528793629)) (node (lf 12953526425) (lf 8412490009113151242280) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766813) (lf 1071955127001006092) (lf 139103053766813) (lf 139103053766813)) (node (lf 9372081034554964132026) (lf 8781541968785162420236) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1155205) (lf 141304224686273) (lf 15838576720) (lf 1155205)) (node (lf 1384489) (lf 6641539518842936737816) (lf 1384489) (lf 1384489)) (node (lf 17114325179) (lf 1144046258291195948) (lf 17114325179) (lf 17114325179)) (node (lf 15906676963) (lf 6979977267) (lf 15906676963) (lf 15906676963))) (node (node (lf 11879587985) (lf 3522869) (lf 8191147090228696973344) (lf 11879587985)) (node (lf 130304812916909) (lf 1080981568514342936) (lf 130304812916909) (lf 130304812916909)) (node (lf 117661167575174) (lf 9298194946625347829824) (lf 117661167575174) (lf 117661167575174)) (node (lf 139104127590605) (lf 7305631303900850290696) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143888236557) (lf 3178861) (lf 891809488611885104) (lf 18143888236557)) (node (lf 1532083) (lf 954873082634993692) (lf 1532083) (lf 1532083)) (node (lf 6510272597) (lf 1112479277041090568) (lf 6510272597) (lf 6510272597)) (node (lf 7852564533) (lf 140746884644876) (lf 7852564533) (lf 7852564533))) (node (node (lf 106113677910169) (lf 1008892088102420508) (lf 999920070535397468) (lf 106113677910169)) (node (lf 9224227824150620029082) (lf 7822284270745919422504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 2023504) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067049149) (lf 9445732841830971326476) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 720660608143589402) (lf 13356032135)) (node (lf 97318121824393) (lf 8412471985918548705304) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788228421268288176160) (lf 9298194936729743179822) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 131407143526599) (lf 1112511168515915868) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5838725143) (lf 3408193) (lf 1062937480238071840) (lf 5838725143)) (node (lf 16040468655) (lf 1144046256949018648) (lf 16040468655) (lf 16040468655)) (node (lf 15705260236) (lf 1035953272043389028) (lf 15705260236) (lf 15705260236)) (node (lf 13503584176538449985582) (lf 792708306576998408) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 121508719730843) (lf 3449251) (lf 999895881279586352) (lf 121508719730843)) (node (lf 466967) (lf 1135039057962696732) (lf 466967) (lf 466967)) (node (lf 6241869907) (lf 1062947927477813256) (lf 6241869907) (lf 6241869907)) (node (lf 2040055) (lf 720652911562194956) (lf 2040055) (lf 2040055))) (node (node (lf 8265006124671624773776) (lf 864790094165835828) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311917) (lf 9150539916047970631720) (lf 68723839311917) (lf 68723839311917)) (node (lf 1144037465621479582) (lf 98416626106394) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445872510601273245884) (lf 130852219371546) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 7379382255801213173892) (lf 3359007) (lf 792718203792261146) (lf 7379382255801213173892)) (node (lf 102266259734690) (lf 9150368770466037219352) (lf 102266259734690) (lf 102266259734690)) (node (lf 141300197630113) (lf 1080987067951611956) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 630578719991365640) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825475609) (lf 3178833) (lf 9445804910420125663264) (lf 3825475609)) (node (lf 11215908654132681343016) (lf 8264898035527627112476) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 184724396580942) (lf 1080989269256601686) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 9445624753240890982408) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960982613844549654) (lf 123154966773771) (lf 108858631127110) (lf 10551960982613844549654)) (node (lf 2023575) (lf 9150422816960100646942) (lf 2023575) (lf 2023575)) (node (lf 1810525) (lf 1112497969007476748) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 792710505600253964) (lf 8389615723) (lf 8389615723))) (node (node (lf 88255274414894044227608610) (lf 16107765904) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100906021021) (lf 1117024660258488360) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321697) (lf 891811143516471332) (lf 6510321697) (lf 6510321697)) (node (lf 140204578824415) (lf 122056797306916) (lf 140204578824415) (lf 140204578824415)))))) (node (node (node (node (node (lf 155653) (lf 9445881518900173848766) (lf 103365904662576) (lf 155653)) (node (lf 125905424130211) (lf 1008923973939626070) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472877) (lf 6862999537914772619308) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510223393) (lf 135800692539428) (lf 6510223393) (lf 6510223393))) (node (node (lf 1155085) (lf 3211553) (lf 8117459189826991996954) (lf 1155085)) (node (lf 1417261) (lf 8412526029114077249560) (lf 1417261) (lf 1417261)) (node (lf 9445602264933327044768) (lf 1035937877941076026) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13355992209000642732130) (lf 8781280757807751200776) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 828750302635278472) (lf 3342673) (lf 8191147092427720228900) (lf 828750302635278472)) (node (lf 132503030849709) (lf 9297915703657241051164) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 1144046261109768278) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990128) (lf 1071931485487497224) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14966595743) (lf 131951596429336) (lf 990900776652734534) (lf 14966595743)) (node (lf 3825639449) (lf 8412724190796216795166) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 990890333708189708) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 8781442889593360089100) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335431) (lf 141304359002353) (lf 140750105870396) (lf 1335431)) (node (lf 6912548903) (lf 6198808653873847435288) (lf 6912548903) (lf 6912548903)) (node (lf 4228341791) (lf 9150539918246993887276) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 1112510067527876678) (lf 15772475619) (lf 15772475619))) (node (node (lf 11745353863) (lf 3522863) (lf 8781713113267584204826) (lf 11745353863)) (node (lf 15906250925) (lf 131954818351128) (lf 15906250925) (lf 15906250925)) (node (lf 125358554316932) (lf 8265105220901695832128) (lf 125358554316932) (lf 125358554316932)) (node (lf 1639378441399517228) (lf 6051225685288554807304) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 120407194837147) (lf 3457381) (lf 1153011673150914596) (lf 120407194837147)) (node (lf 8855301943827497320616) (lf 1080962877084827676) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839052823) (lf 1144050660901109880) (lf 5839052823) (lf 5839052823)) (node (lf 2056403) (lf 87970325725196) (lf 2056403) (lf 2056403))) (node (node (lf 53330676293657) (lf 756688309945958424) (lf 1153042459476590672) (lf 53330676293657)) (node (lf 9150449853405299277976) (lf 9150368779262130241576) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 12013830180) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492541) (lf 1062926485121794060) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764803079) (lf 9482770506747171700928) (lf 129757136912476) (lf 4764803079)) (node (lf 26940786647049) (lf 1080950782188306456) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260913) (lf 8265006131814288850990) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906676901) (lf 129754385449040) (lf 15906676901) (lf 15906676901))) (node (node (lf 792721505079361672) (lf 3506487) (lf 846764697855688736) (lf 792721505079361672)) (node (lf 130304812884109) (lf 1080987066072563736) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490503816) (lf 9372062987713613070400) (lf 13490503816) (lf 13490503816)) (node (lf 8855504637150434525356) (lf 8707583853505326350344) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 51131384569883) (lf 3342701) (lf 8781541988576371720240) (lf 51131384569883)) (node (lf 93091568025198314593337380) (lf 9298122869240100470812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120885273) (lf 846751504722788360) (lf 8120885273) (lf 8120885273)) (node (lf 16712114357) (lf 7305604284502109274124) (lf 16712114357) (lf 16712114357))) (node (node (lf 123705863938201) (lf 864783497096069160) (lf 1071977664976060508) (lf 123705863938201)) (node (lf 68723839311931) (lf 963880282695057448) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664121374) (lf 15972810803) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653501) (lf 9445804899425009385484) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740061028098481635332) (lf 3178765) (lf 6936714446720102334490) (lf 9740061028098481635332)) (node (lf 792726454291169416) (lf 7084324427007554584600) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 141300197744817) (lf 9297996781644673400884) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720617126) (lf 129754385449064) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14429659287) (lf 3162439) (lf 8707854082677108604960) (lf 14429659287)) (node (lf 1433767) (lf 6862900449926877265948) (lf 1433767) (lf 1433767)) (node (lf 14832738445) (lf 138554572865660) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735783) (lf 7305757404690416893960) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 846764701413228684) (lf 3416479) (lf 8781713125362212110384) (lf 846764701413228684)) (node (lf 1515687) (lf 7084324430306089467934) (lf 1515687) (lf 1515687)) (node (lf 104576584825608357357961242) (lf 720652909616037900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131113) (lf 8781370831999322030092) (lf 8121131113) (lf 8121131113))) (node (node (lf 11208532131) (lf 1135009370343440442) (lf 11208532131) (lf 11208532131)) (node (lf 68723570745373) (lf 9150548923247225389096) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051153) (lf 87966299349024) (lf 53332690051153) (lf 53332690051153)) (node (lf 69826438225983) (lf 10738073632) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 155655) (lf 70927023841377) (lf 122057602613296) (lf 155655)) (node (lf 125905692598437) (lf 131956428898400) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971869) (lf 9297969755648862617644) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212065) (lf 1071955128611618852) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9887652997285959254020) (lf 3326241) (lf 990876586591518746) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 7896044216647034552344) (lf 33538393350157) (lf 33538393350157)) (node (lf 811075) (lf 9298167921729048674362) (lf 811075) (lf 811075)) (node (lf 1941739) (lf 90169080578056) (lf 1941739) (lf 1941739))) (node (node (lf 828750302635278472) (lf 3178845) (lf 8117414159328276348964) (lf 828750302635278472)) (node (lf 132503030849681) (lf 7084324429206577840156) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569875) (lf 1117024664016584800) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 8707854069482969071624) (lf 974965) (lf 974965))) (node (node (lf 14966579355) (lf 131952938606636) (lf 999907975907491910) (lf 14966579355)) (node (lf 3825541145) (lf 9150611968144450551838) (lf 3825541145) (lf 3825541145)) (node (lf 12839492372788973043740) (lf 999876091076919308) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 8707709956493916209164) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 872488965) (lf 141304358904033) (lf 13288407110) (lf 872488965)) (node (lf 11745435815) (lf 7822122132363240767512) (lf 11745435815) (lf 11745435815)) (node (lf 8523341855) (lf 1080987067414741036) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 1112519963132674118) (lf 1876069) (lf 1876069))) (node (node (lf 11678236816) (lf 3260721) (lf 8117306070738196004896) (lf 11678236816)) (node (lf 12684992653) (lf 8265096191712208519192) (lf 12684992653) (lf 12684992653)) (node (lf 12027736550504854511682) (lf 9298122889031309770816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104127639781) (lf 693629114774667272) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 120409073868947) (lf 3178857) (lf 9445723847825856102436) (lf 120409073868947)) (node (lf 8855301943827363070096) (lf 9297996768450533867548) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609976631447) (lf 1112466082901360648) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 108861046964236) (lf 1728691) (lf 1728691))) (node (node (lf 10625756967207516225560) (lf 1035911486843437080) (lf 1153043558988234832) (lf 10625756967207516225560)) (node (lf 94905178124558541550665754) (lf 1080962877890134056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 16577331248) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658419772) (lf 990868890815528972) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 9482761497348356702400) (lf 130856782774366) (lf 10134560903)) (node (lf 31339370061833) (lf 6641584554839210524696) (lf 31339370061833) (lf 31339370061833)) (node (lf 70922862567473) (lf 1117002670428586030) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731273482311) (lf 135805658841168) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14161207443) (lf 3440955) (lf 8191246169420499304480) (lf 14161207443)) (node (lf 1360121175547961382) (lf 8486529178191163850776) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 876611) (lf 1026938376207237206) (lf 876611) (lf 876611)) (node (lf 1957999) (lf 7305649318299359805448) (lf 1957999) (lf 1957999))) (node (node (lf 51131384569869) (lf 3359091) (lf 1062946276331094064) (lf 51131384569869)) (node (lf 134702859460773) (lf 9371954881531346681884) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967193) (lf 98415418146824) (lf 8120967193) (lf 8120967193)) (node (lf 16443547861) (lf 693631315408535564) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677861009) (lf 131952670801960) (lf 1062971565098729566) (lf 106113677861009)) (node (lf 33539064438813) (lf 131954818482216) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025162911) (lf 806234503587856410) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664395965) (lf 103364428267546) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 110510650499207) (lf 3293453) (lf 8191093043734633545754) (lf 110510650499207)) (node (lf 11745468579) (lf 1080958478769815576) (lf 11745468579) (lf 11745468579)) (node (lf 141300197728441) (lf 9298023803242437673012) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500754985) (lf 76974940848136) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429708439) (lf 3293511) (lf 8707863089876363362336) (lf 14429708439)) (node (lf 16040452263) (lf 9150296715071022415900) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 9150548947436481200212) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 8781496930589865377800) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 990895282651873420) (lf 3383707) (lf 8707755018878469062716) (lf 990895282651873420)) (node (lf 1466535) (lf 7084360459103108497438) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 792710503654096908) (lf 14832853147) (lf 14832853147)) (node (lf 141303956283577) (lf 7305649320498383061004) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1859747) (lf 131954281414720) (lf 1859747) (lf 1859747)) (node (lf 106115557187741) (lf 9150593959243499175976) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838175) (lf 990879885126164512) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711701987074490430) (lf 129753110380576) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 286739) (lf 70927023611969) (lf 140749300564016) (lf 286739)) (node (lf 6641602578041397330052) (lf 1117019161089736806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697948) (lf 8265006130714777223212) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709958095008) (lf 96762392371248) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 112711552966797) (lf 3326245) (lf 1071941381092147226) (lf 112711552966797)) (node (lf 59927477723173) (lf 1080966175351324696) (lf 59927477723173) (lf 59927477723173)) (node (lf 15369674953) (lf 1008916280579457088) (lf 15369674953) (lf 15369674953)) (node (lf 1925347) (lf 9127460872) (lf 1925347) (lf 1925347))) (node (node (lf 50031738740763) (lf 3342685) (lf 8117459195324550135844) (lf 50031738740763)) (node (lf 106114751766673) (lf 9297933718055750565916) (lf 106114751766673) (lf 106114751766673)) (node (lf 7852499029) (lf 9372063005305799114848) (lf 7852499029) (lf 7852499029)) (node (lf 2056437) (lf 8707863076682223829000) (lf 2056437) (lf 2056437))) (node (node (lf 1318945) (lf 16107765827) (lf 1071965570348154950) (lf 1318945)) (node (lf 12416622745) (lf 7084324435803647606824) (lf 12416622745) (lf 12416622745)) (node (lf 123709890977949) (lf 1062947927746248716) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816699) (lf 8191246158425383026700) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074084997) (lf 141304224751841) (lf 14764703824) (lf 11074084997)) (node (lf 15503581351) (lf 1080949682676662296) (lf 15503581351) (lf 15503581351)) (node (lf 17114341567) (lf 9150611975841031946284) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971941) (lf 135804450734160) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11879456909) (lf 3424565) (lf 9445471644047699640352) (lf 11879456909)) (node (lf 97318390243469) (lf 9371900836136794882072) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 9298167925027583557696) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091597) (lf 8707556831907562078216) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 981886983818403986) (lf 3391851) (lf 8781713118765142343716) (lf 981886983818403986)) (node (lf 417827) (lf 1080969474154692636) (lf 417827) (lf 417827)) (node (lf 1108003719927611542) (lf 806232303356608520) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566565) (lf 9396092940) (lf 8389566565) (lf 8389566565))) (node (node (lf 106113677910173) (lf 837755302262030364) (lf 1071986461069115472) (lf 106113677910173)) (node (lf 138001394393243) (lf 1080966176425066536) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 655411) (lf 1826911) (lf 1826911)) (node (lf 141304224768189) (lf 999876090070286348) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1368199) (lf 3547567) (lf 140753327095916) (lf 1368199)) (node (lf 89464347826477860678582308) (lf 7822176175558769311768) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96716463925156082222497824) (lf 9150593962542034059310) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108203214755541699262988326) (lf 999920069864292403) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1677910023) (lf 3309885) (lf 990879885126402080) (lf 1677910023)) (node (lf 11879702695) (lf 9298194924635115274264) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 1035951073020133472) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 8707601867903835865096) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121506840682651) (lf 3539315) (lf 8707854091473201627184) (lf 121506840682651)) (node (lf 1098979476296319140) (lf 9150620974244193681436) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248956256280) (lf 999897532694511624) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1040503) (lf 6493974566855176880140) (lf 1040503) (lf 1040503))) (node (node (lf 7084274890716363292816) (lf 131952939237420) (lf 9445804944504986124382) (lf 7084274890716363292816)) (node (lf 35738221977629) (lf 8265096200508301541416) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612319) (lf 846761400327438362) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345000124) (lf 122056126218266) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 110512261177481) (lf 3162395) (lf 792718202181648410) (lf 110512261177481)) (node (lf 15772115117) (lf 7822203197156533583896) (lf 15772115117) (lf 15772115117)) (node (lf 106115288670369) (lf 131954818580532) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843598311464) (lf 6493884492663606050824) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 2214797335) (lf 3244363) (lf 1071944679627227168) (lf 2214797335)) (node (lf 35737416622125) (lf 6862945485923151052828) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580942) (lf 1144046260975550548) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144046262788374702) (lf 891787499989942280) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 52229017165851) (lf 3539327) (lf 1071960072790016060) (lf 52229017165851)) (node (lf 2023615) (lf 9297969747952281223198) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 891789696731340812) (lf 14698569883) (lf 14698569883)) (node (lf 140754200477880) (lf 8707601870102859120652) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 55528894308389) (lf 117661167124566) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021045) (lf 9298185926231953539112) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 1112485875990003748) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358887647) (lf 108862657576996) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1106053) (lf 70926620958785) (lf 122058407919676) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1135043455203901560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 131954818514988) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 891816092325429308) (lf 6913040483) (lf 6913040483))) (node (node (lf 918828892453707908) (lf 3359023) (lf 8707854079378573721626) (lf 918828892453707908)) (node (lf 90673421238059478307602444) (lf 1080969473886257176) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125358554317000) (lf 7896161332227578953792) (lf 125358554317000) (lf 125358554317000)) (node (lf 68726792478765) (lf 129751499767816) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 85232590957988797898440714) (lf 3277151) (lf 990882084149657636) (lf 85232590957988797898440714)) (node (lf 132504104607913) (lf 7084360458003596869660) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 1117024664285020260) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 1071931485487693832) (lf 2056439) (lf 2056439))) (node (node (lf 35736342749209) (lf 131956831207435) (lf 999920069864292432) (lf 35736342749209)) (node (lf 16711688377) (lf 8486276985408123666472) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928845) (lf 1153057303689166860) (lf 123709890928845) (lf 123709890928845)) (node (lf 2072701) (lf 9445624755439914237964) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1351813) (lf 141303956250849) (lf 15972810832) (lf 1351813)) (node (lf 22542605918217) (lf 7822131139562495524888) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819226783) (lf 8486313017503677579310) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 12013338704) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 88520417976457) (lf 3359031) (lf 8707655924293503942688) (lf 88520417976457)) (node (lf 130304007577741) (lf 9150548914451132366872) (lf 130304007577741) (lf 130304007577741)) (node (lf 126457260597382) (lf 1117024661869101120) (lf 126457260597382) (lf 126457260597382)) (node (lf 139104127590573) (lf 720650712538939400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537319477275) (lf 3195245) (lf 8117459201921619902512) (lf 33537319477275)) (node (lf 1466531) (lf 1008916278163537948) (lf 1466531) (lf 1466531)) (node (lf 8120885333) (lf 806241099449761800) (lf 8120885333) (lf 8120885333)) (node (lf 7852433461) (lf 5903651734897633214476) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677910161) (lf 1035913685866692636) (lf 8707863122861712195676) (lf 106113677910161)) (node (lf 1548349) (lf 7896071247040891846696) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 16577708126) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719085) (lf 1062926485121990668) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1122313) (lf 3227913) (lf 8117288053041151606810) (lf 1122313)) (node (lf 101716705222821) (lf 8486258962213521129496) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268019740704) (lf 7084387492795500675124) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143297191) (lf 135804450832476) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517438318590189256710) (lf 3440961) (lf 1071944679627030560) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 9298275989428408090648) (lf 11879702695) (lf 11879702695)) (node (lf 1810637) (lf 131956697792612) (lf 1810637) (lf 1810637)) (node (lf 13503584176538181550126) (lf 8117360100739585015816) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 103914654638221) (lf 3187075) (lf 8707863098672456384560) (lf 103914654638221)) (node (lf 516119) (lf 9298275991627431346204) (lf 516119) (lf 516119)) (node (lf 8255152219) (lf 1071955126732570632) (lf 8255152219) (lf 8255152219)) (node (lf 2089207) (lf 8117288045344570212364) (lf 2089207) (lf 2089207))) (node (node (lf 8265006124671624741008) (lf 131953476108340) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723839311901) (lf 9298113868637915480104) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144037465621446814) (lf 135800021450778) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2089087) (lf 90170691190816) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7379454313395251101828) (lf 3408159) (lf 8707655920994969059354) (lf 7379454313395251101828)) (node (lf 128654538801314) (lf 9297942723055982067736) (lf 128654538801314) (lf 128654538801314)) (node (lf 7121298999747529801888) (lf 9298167918430513791028) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315742819) (lf 8117197971152999383048) (lf 7315742819) (lf 7315742819))) (node (node (lf 3825410057) (lf 3211601) (lf 6936768495413189017636) (lf 3825410057)) (node (lf 1369121227842879528) (lf 8412471988117571960860) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 184724396580942) (lf 1080990368768245846) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 990866690986868744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805829787) (lf 123154966773827) (lf 1062958370958999622) (lf 10805829787)) (node (lf 9076653869361316282518) (lf 1080969474288910366) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 98415686582284) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 8117360102938608271372) (lf 8389615707) (lf 8389615707))) (node (node (lf 88255274378863047984037892) (lf 136352864796792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138605) (lf 1135039058768003112) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313297) (lf 1112497970618089508) (lf 70925010313297) (lf 70925010313297)) (node (lf 140203773386943) (lf 11006705700) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 286725) (lf 9408965512754617893054) (lf 108863462883376) (lf 286725)) (node (lf 125905692565667) (lf 1035945571703898198) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472861) (lf 7084360466799689891884) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838113) (lf 1112511164757819428) (lf 8657838113) (lf 8657838113))) (node (node (lf 1206980094170578948) (lf 3244321) (lf 8191246166121964421146) (lf 1206980094170578948)) (node (lf 33538393350181) (lf 8486313005409049673752) (lf 33538393350181) (lf 33538393350181)) (node (lf 9445602263833815416992) (lf 8412724206189379584058) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040960235) (lf 9445363544462503018504) (lf 16040960235) (lf 16040960235))) (node (node (lf 87971199107208) (lf 3227993) (lf 8707655926492527198244) (lf 87971199107208)) (node (lf 97318524493969) (lf 9371702679952213475356) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916691) (lf 1080989269927690336) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837104) (lf 1152996279988125704) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 122608365609119) (lf 131952669949963) (lf 8707854103567829532742) (lf 122608365609119)) (node (lf 8120639541) (lf 8486511167091189219358) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 990868891822161932) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255266875) (lf 7305757406889440149516) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1335443) (lf 141304359002337) (lf 13288210502) (lf 1335443)) (node (lf 3154436131) (lf 6346382606463792283672) (lf 3154436131) (lf 3154436131)) (node (lf 8523341883) (lf 1080981569856520236) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 1062958375723958342) (lf 15504007331) (lf 15504007331))) (node (node (lf 95668115996806) (lf 3178801) (lf 6493992592248802672672) (lf 95668115996806)) (node (lf 12684992677) (lf 1117002668952191000) (lf 12684992677) (lf 12684992677)) (node (lf 1630279) (lf 8486466149786613104704) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 6493947543058389352456) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 120409073885339) (lf 3408231) (lf 8191345250811324891172) (lf 120409073885339)) (node (lf 8855234388183685070992) (lf 9297969746852769595420) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641470535) (lf 1144052859924365436) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 90169349013516) (lf 2056371) (lf 2056371))) (node (node (lf 10625612834976808796184) (lf 864774701003046936) (lf 122052770775120) (lf 10625612834976808796184)) (node (lf 1531963) (lf 7084360464600666636328) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 11006828580) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889361469) (lf 1071933684510752780) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4764917767) (lf 9482770506747171569856) (lf 130856648556636) (lf 4764917767)) (node (lf 57727649128485) (lf 9150296712871999160344) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356162593) (lf 963880283097710638) (lf 35738356162593) (lf 35738356162593)) (node (lf 16443547813) (lf 129750358917200) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 3522871) (lf 8781496943784004911136) (lf 1204243)) (node (lf 8707709976289488437388) (lf 9150593950447406153752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745551) (lf 9372081002112122585152) (lf 745551) (lf 745551)) (node (lf 9298240007368015970476) (lf 8781370829800298774536) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 33537319477261) (lf 3285391) (lf 990888681219424304) (lf 33537319477261)) (node (lf 11363716799950966136882) (lf 8486511165991677591580) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967253) (lf 1112492471180820488) (lf 8120967253) (lf 8120967253)) (node (lf 16980549861) (lf 693631313797922828) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677893777) (lf 109962438246440) (lf 1153042459476688988) (lf 106113677893777)) (node (lf 33539064504365) (lf 1008916278968844328) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424395685918) (lf 15973376110) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224522429) (lf 87971265249306) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1188972293469052934) (lf 3195149) (lf 7305649328194964455450) (lf 1188972293469052934)) (node (lf 828755251310133384) (lf 7822194189957278826520) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 141300197744801) (lf 900825490670485556) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 130849266532403) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671546515) (lf 3211591) (lf 8781641058972081029152) (lf 10671546515)) (node (lf 1564847) (lf 7084261378811794538524) (lf 1564847) (lf 1564847)) (node (lf 15906480269) (lf 1144050658216755320) (lf 15906480269) (lf 15906480269)) (node (lf 132507192058031) (lf 8117414143935113560072) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 990879889489084556) (lf 3441021) (lf 8117459208518689669180) (lf 990879889489084556)) (node (lf 1515671) (lf 8264925058224903012382) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 720652914179440652) (lf 14967087323) (lf 14967087323)) (node (lf 8658034793) (lf 9445453618654073847820) (lf 8658034793) (lf 8658034793))) (node (node (lf 1351843) (lf 954868683783176256) (lf 1351843) (lf 1351843)) (node (lf 95509714830349899919622172) (lf 8412724196293774934056) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329693) (lf 98417028759584) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711704186634747966) (lf 120957017227296) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 286727) (lf 70927023841345) (lf 11812012080) (lf 286727)) (node (lf 125906229469349) (lf 1117015862554853472) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905906333) (lf 7084387488397454164012) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345490593) (lf 1112519960850972708) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 95118293082253) (lf 3195173) (lf 999883785980477466) (lf 95118293082253)) (node (lf 59927477755949) (lf 8264979098121896673304) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295867593) (lf 9150611983537613340730) (lf 14295867593) (lf 14295867593)) (node (lf 16040943843) (lf 96766150443016) (lf 16040943843) (lf 16040943843))) (node (node (lf 101165808427144) (lf 3195229) (lf 8707709969688055742500) (lf 101165808427144)) (node (lf 106114751766697) (lf 8264916049926136627228) (lf 106114751766697) (lf 106114751766697)) (node (lf 981902380739747986) (lf 1135039062526099552) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1007715) (lf 8781641045777941495816) (lf 1007715) (lf 1007715))) (node (node (lf 14966579351) (lf 109964048228416) (lf 8707863110767084290118) (lf 14966579351)) (node (lf 8120639513) (lf 9150620975343705309214) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441811996) (lf 1112511163147206668) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980598971) (lf 8781496932788888633356) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 141304358904001) (lf 129755660517446) (lf 2483101701)) (node (lf 11342766215) (lf 7895909108658213191704) (lf 11342766215) (lf 11342766215)) (node (lf 12953575611) (lf 9150593961442522431532) (lf 12953575611) (lf 12953575611)) (node (lf 59930430972003) (lf 120952453726259) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 11678236806) (lf 3309873) (lf 8191093047033168429088) (lf 11678236806)) (node (lf 15906349229) (lf 1080980469002698776) (lf 15906349229) (lf 15906349229)) (node (lf 12027664488512300269574) (lf 8486511185782886891584) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307900350637) (lf 8117261021547782684680) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 837756402579759250) (lf 3211625) (lf 8707863092075386617892) (lf 837756402579759250)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 12013600776) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 9395896332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756967207516209176) (lf 131951597060120) (lf 129749620686928) (lf 10625756967207516209176)) (node (lf 12819341499) (lf 9150395800859894513704) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811278492) (lf 12617932860) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658288700) (lf 8707854071681992327180) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 15838576744) (lf 11208302727)) (node (lf 57728186064937) (lf 6862945483724127797272) (lf 57728186064937) (lf 57728186064937)) (node (lf 70922862567457) (lf 1144024268192858158) (lf 70922862567457) (lf 70922862567457)) (node (lf 61029942616135) (lf 140746078945331) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161240211) (lf 3522875) (lf 8707755003485306273824) (lf 14161240211)) (node (lf 1360147563827028006) (lf 1080989265095852056) (lf 1360147563827028006) (lf 1360147563827028006)) (node (lf 876635) (lf 1035945575461994582) (lf 876635) (lf 876635)) (node (lf 69826438324327) (lf 738665111048454152) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10478164998020239958042) (lf 3391859) (lf 1071953475720052784) (lf 10478164998020239958042)) (node (lf 846777897163571364) (lf 8486529180390187106332) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549304248956272724) (lf 74774777298952) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443547829) (lf 8707556834106585333772) (lf 16443547829) (lf 16443547829))) (node (node (lf 123705863905425) (lf 810742500590780460) (lf 1071978764487688286) (lf 123705863905425)) (node (lf 68723570860077) (lf 1135017068535447592) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 792718200235491354) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104127525053) (lf 108861986488346) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 110511187370119) (lf 3326221) (lf 8707601877799440515098) (lf 110511187370119)) (node (lf 12550791341) (lf 9150359763266782461976) (lf 12550791341) (lf 12550791341)) (node (lf 106115557105825) (lf 9371810779537410097204) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500738601) (lf 5682227753418909384712) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429642887) (lf 3342663) (lf 8781650066171335786528) (lf 14429642887)) (node (lf 16040583343) (lf 9297870667660967264284) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1080987070099095636) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 891787498379329544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990895282853224588) (lf 3408255) (lf 8781541995173441486908) (lf 990895282853224588)) (node (lf 1466519) (lf 8264952079822667284510) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 792710508217499660) (lf 14967070931) (lf 14967070931)) (node (lf 140754200477940) (lf 738667310071709708) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1351717) (lf 1116998270368809024) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 9298167911833444024360) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338081) (lf 990890335050367008) (lf 6510338081) (lf 6510338081)) (node (lf 141304358985967) (lf 130852622024736) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 548883) (lf 70926889590881) (lf 108864268189756) (lf 548883)) (node (lf 8412526040113757855906) (lf 136355549151352) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401632412) (lf 1080969475228434476) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564941984) (lf 96765009854512) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 918820095555379332) (lf 3457321) (lf 1153006175592775706) (lf 918820095555379332)) (node (lf 59926403915789) (lf 9150422813661565763608) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295834757) (lf 1035937878343729216) (lf 14295834757) (lf 14295834757)) (node (lf 2056427) (lf 120955406614536) (lf 2056427) (lf 2056427))) (node (node (lf 85231410240267290920763402) (lf 3162463) (lf 8191246171619522560036) (lf 85231410240267290920763402)) (node (lf 132504104607917) (lf 8264925057125391384604) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804051) (lf 9372081019704308629600) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 8781650052977196253192) (lf 2007267) (lf 2007267))) (node (node (lf 18144022470681) (lf 138551887888451) (lf 8781713137456840015942) (lf 18144022470681)) (node (lf 16711622837) (lf 900814494748737576) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 1112518859728715788) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250171) (lf 891789699013197836) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122437) (lf 141304224751809) (lf 14898937936) (lf 1122437)) (node (lf 15503515783) (lf 9297861658262689251352) (lf 15503515783) (lf 15503515783)) (node (lf 12819325103) (lf 1117024660526923820) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918501) (lf 122057803939920) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 10805715081) (lf 3473717) (lf 792721500716531744) (lf 10805715081)) (node (lf 130304007577765) (lf 8265105198911463276568) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044231) (lf 9371954901322555981888) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091565) (lf 6051252706886319079432) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 981886983952621714) (lf 3441003) (lf 9445795905419894161444) (lf 981886983952621714)) (node (lf 417811) (lf 9150449837458353291292) (lf 417811) (lf 417811)) (node (lf 1108007568553853078) (lf 1112477078017802248) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566549) (lf 129751768203276) (lf 8389566549) (lf 8389566549))) (node (node (lf 123705863954589) (lf 864776900026302492) (lf 1153051255569743952) (lf 123705863954589)) (node (lf 12819325083) (lf 9150422822457658785832) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 1466448) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 8707863078881247084556) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1630343) (lf 3383707) (lf 6936696432321592819738) (lf 1630343)) (node (lf 97318121824421) (lf 7895963151853741735960) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241712) (lf 8486529190285791756334) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108203214782563847118569510) (lf 999920075568562268) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5838675991) (lf 3350935) (lf 999887084515360800) (lf 5838675991)) (node (lf 12819243183) (lf 1117024659184746520) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 131956429357152) (lf 1925325) (lf 1925325)) (node (lf 13503584176538450182222) (lf 8781388844198808289288) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 103914386186381) (lf 3252619) (lf 8781641067768174051376) (lf 103914386186381)) (node (lf 1098981675319574692) (lf 9298194926834138529820) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1794139) (lf 98415418343432) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 6936696424625011425292) (lf 974951) (lf 974951))) (node (node (lf 8264866511433774596240) (lf 864786795630952494) (lf 1071986461069115496) (lf 8264866511433774596240)) (node (lf 68723839311925) (lf 8486457129393218813992) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621479638) (lf 891811142845382682) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872513899808129212) (lf 10335617050) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 110512261243017) (lf 3195163) (lf 8117360110635189665818) (lf 110512261243017)) (node (lf 15772016803) (lf 7895990173451506008088) (lf 15772016803) (lf 15772016803)) (node (lf 141300197695665) (lf 8265105214304626065460) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361843598295080) (lf 6936606350433440595976) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 31338296188937) (lf 3260747) (lf 1153009474127855648) (lf 31338296188937)) (node (lf 35737416622121) (lf 7084306414808068325404) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580942) (lf 1080987070233313366) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144046262788341934) (lf 8707754990291166740488) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10551816850933027127318) (lf 3211649) (lf 990900775847329862) (lf 10551816850933027127318)) (node (lf 1368215) (lf 7084387480700872769566) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 891811141905858572) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 8781388846397831544844) (lf 2056315) (lf 2056315))) (node (node (lf 55528894341157) (lf 123158725263456) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399599773) (lf 1080990365681238056) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510321745) (lf 846775147242684452) (lf 6510321745) (lf 6510321745)) (node (lf 141304358887615) (lf 11006509092) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204357) (lf 14167680482238421467200) (lf 12617318460) (lf 1204357)) (node (lf 8412526040113757855876) (lf 1144050654458658936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592287) (lf 7896161321232462676012) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 108863664291910) (lf 15504023779) (lf 15504023779))) (node (node (lf 10671497351) (lf 3408175) (lf 8781641055673546145818) (lf 10671497351)) (node (lf 11879686309) (lf 963880281621315608) (lf 11879686309) (lf 11879686309)) (node (lf 116561924391044) (lf 8265096213702441074752) (lf 116561924391044) (lf 116561924391044)) (node (lf 68726792429613) (lf 130851011411976) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85232590957989897410068490) (lf 3318163) (lf 999889283538616356) (lf 85232590957989897410068490)) (node (lf 132503030800529) (lf 7896017197248293535772) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839151175) (lf 1117024664419237990) (lf 5839151175) (lf 5839151175)) (node (lf 2023635) (lf 8781713103371979554824) (lf 2023635) (lf 2023635))) (node (node (lf 53330676293663) (lf 138554572242955) (lf 120953259130960) (lf 53330676293663)) (node (lf 12416524441) (lf 1080958479843557416) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 10737836064) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727732019293) (lf 990868890010124300) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1105927) (lf 141303956119745) (lf 17180917840) (lf 1105927)) (node (lf 26940786663433) (lf 7895918115857467949080) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325167) (lf 8264979110216524578862) (lf 17114325167) (lf 17114325167)) (node (lf 15369789605) (lf 7986806864) (lf 15369789605) (lf 15369789605))) (node (node (lf 97316510998665) (lf 3408183) (lf 8781442900588476366880) (lf 97316510998665)) (node (lf 103915460010125) (lf 9298122867041077215256) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035945575462789254) (lf 1135039060378615872) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104127393965) (lf 8117288043145546956808) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 51129505521691) (lf 3244397) (lf 8191246178216592326704) (lf 51129505521691)) (node (lf 1466515) (lf 1035937875927810076) (lf 1466515) (lf 1466515)) (node (lf 5839167513) (lf 1112485874110955528) (lf 5839167513) (lf 5839167513)) (node (lf 16980582645) (lf 6051225687487578062860) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863954577) (lf 131951865495580) (lf 8781650099156684619868) (lf 123705863954577)) (node (lf 35738222026805) (lf 8265006128515753967656) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 1466472) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 1071933684510949388) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9740061028098481635332) (lf 3260681) (lf 720660609754202138) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 1080956279746527256) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228420168508112928) (lf 8264979113515059462196) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1108016365720846534) (lf 1071977669606621276) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10268893331) (lf 3473729) (lf 1153009474127659040) (lf 10268893331)) (node (lf 12819243183) (lf 9372062965723380514840) (lf 12819243183) (lf 12819243183)) (node (lf 1941709) (lf 131956832010342) (lf 1941709) (lf 1941709)) (node (lf 132507192090855) (lf 8191147077034557440008) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 121506840682637) (lf 3219847) (lf 8781650074967428808752) (lf 121506840682637)) (node (lf 93696104730989123072213014) (lf 900812295054360606) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 1112519958971924488) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 8191075021639542636556) (lf 2023655) (lf 2023655))) (node (node (lf 8265006124671490523280) (lf 1135006071808557108) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 33538661785629) (lf 8265105207707556298792) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144036915530088606) (lf 1071955127940530202) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023824991) (lf 96767761055776) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 7379454317793297612932) (lf 3440927) (lf 8117414153830718210074) (lf 7379454317793297612932)) (node (lf 128655344124076) (lf 6862999526919656341528) (lf 128655344124076) (lf 128655344124076)) (node (lf 9445602264933595545776) (lf 9150620987438333214772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255283307) (lf 8190984947447971807240) (lf 8255283307) (lf 8255283307))) (node (node (lf 10330428900450345598984) (lf 3244369) (lf 7305703376888051138596) (lf 10330428900450345598984)) (node (lf 1369129474381430828) (lf 8486258964412544385052) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 22549364817) (lf 9150621006130030886998) (lf 22549364817) (lf 22549364817)) (node (lf 141303419363505) (lf 999873890375827464) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 122606352326811) (lf 16107307019) (lf 1071965570347958342) (lf 122606352326811)) (node (lf 1515577) (lf 7896161313535881281566) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 76973800554508) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 8191147079233580695564) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414891845003001860) (lf 1008922874427998292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557138589) (lf 1144046258022760488) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555735073) (lf 90165322604580) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099734106334) (lf 129753378816036) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p39612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178426a85f71f6218143fa8f5d030a176a451c7f50bb51f0601b807e8f6b1ed43e0872e8fdb014426184bc844f178427680d509be17dc27584d525d61fd42ed85d7030a063c0c88605044e4bb21a1c247242d089e3b08057010a0ef440484d709ba37c48728def25de197425a837d1cae0dfc23680a30dea1bfc06290b918860d0c21587ed12d6089a1a1cc9b05ee2f4403883a1155215346734227a1ca42e4148837f1be20ef445888d908b2326c3f689731296228c1a182470c6a47a411382d286870dfc6f683bd215a0d2c1a18c669887313c62184210fda4a8422c52ef89ba015c26b84bd0df2130c16482e31d7e4b5c85c52ed89ba438a975c05709da035426f85f709ba472430290e7030a02a405780bb016e0b248ab8f0f05224ba690a91c4a5cf0a9c972c1e704314a6e49d894312ba247c43a886d25354b8e96c808881ab137c06a52e18f560a640a692df8d4a47ac04552dda57a244a233c46708f20df296dc33f067a00a296cd1eb0d494b5e14892149cb74b040574e5781561b9c4fd40d589ba13ac06a862f8bee181487040d589d6138426e893325be4b7402b92d70c5e02ac05482e305da4b6c02b84eb0bee035472d8e571e124b0401b84c324cf040c03d49338bee3eaa317c4eb09ba02ec96d80b725b24b5c06ac02d04a213a427584ed099217dc8de8e551cb20a44044921510da219c48f895f128622bc499885b0d460c0c03180690c5e107406a804301fa15341af8675118e499c32c52df89d213ac2fb9182a5bb13ac27685f7237d4b6e2fb9150a5b317dc7845215805a094490a52d78bee46ea96ac2eb015d4b4e42686e9108d4b4617580aaa59f247c45752cd82fa04c2965c1850bb14b2696392c90bd617dc8e052c9a58e46942f191aca58f17b430185f923394b16273809ca587479c25e520789c6481a960c18103060df2105c22504154afe2ff84fea57b247c4a152bb89c2027295cc39f02194ade26c85d88dc31b8426d52b581d214ca937c75d087649ba401c75d10054ace19c839506a54ac67aa814321714abe30685aea55b0224955c4f7255321bc46b8904a54f10d423f52a592ae21723bac75b0ee94a8e4af893ca0ef052483b43ad8666044c1d652a191b225ae4b6896a8ee31d6c1d08770a53f0dcc242529d838e120a94dc087000a046294cc8e512754a5e8f68864a52b140c29a5293922e257447d529192b622d2464c96d11913a8e0a18ea2a51f08c4331526b8eb60e84935528d8eb61dc2945c75b24d522ee199842502261d4c1c780d311754a262198484a50f1c943ea5279887e1bca917c74724f10c761cc8435063a11fa45dc17910ff0d7c917887e90ab215445d434786620d1a942c75d0f121ffa941c33908020e443a58352912f252c44b52818b02044c7e9495992b6256293fc7470fa90d5e19c8356a4fb1e243e9527b86720e441a952798d621f4a93bc1a910ce257c44252759f9a050c80d48e190aa2382939d09b1f5a04ec8714929929624a24a6c75b0e8a0e5c3b8485790ae253438852718c3e198a459c965116549be3ca8802917b215c45e835ea4db08d43738664a4d71cfc3b8526982923f1a933c855125549963c4872ea4c71d3c1aa526190e63c9409f8f3090e7050c09d8fe690a7214c439525f86761d743ca872e86a30ce41a8435586720d5292ec42324b71dfc1d5c333075549663c48800a4af1a3492ac1e704f9494e06f810a976329bc2a38a668473079411c47db8ada04c21a7c339069d1f5e3ed87150fad2e9e57b8ba707922ec2928c76101ca140c299524f8eb61d04558524d8e8e1f64924c7230c9148763ad9248a3e31d243ec445d883a11745e1c35f23e223625dec75b24392eee3af82330c4e1982243cbc3177a14f45dd410f8e2a1c9428d4107821e0d9c0834483890e0d8c241524b8f8621342d4924987421d0c3b9524786c60dc41335245997a348c4078d24a487057c920c03b012d48fe1cf826888cb11dc232837ca47b19cc428c851126548ee16184e70072026291cc39904d248de1b8847ea46b0e743ba51e38076478a168c2d124670d7c918c8a1245f256c460522b8eb648aa916c03b09c20262915c3a10ee92af655e8373100948a61cc839f03b9489e49e895f125d489615a8098a44725cc910c94b11452af63ae85330e4a1ffa135c2310cc90996132836504d52ac61d08772955b2ab45588abd0a762b1a90fc3a30ee948761d18772955b2b0455b853d15592b062a0854715552ad656f8ac10a7a2ad290dc2350c3e198290cc7410edd485e0188289242b022417e921390ce257c4545211815202ac03e807b01da10f41cf91e6a41f0b6c379520d90d6482e4a38910a41300bc1258062a40f1a3426d52058d0e136a901c1ed0e5d224e48f8892a40315bc39751ff8ae6136a8f4c03123d202260408088a3fb09148fdc04500c547e616c80aaa3ef0e7c13151f587361212472c95d11c947ce1af88b123e325b445e4c1b8c9e306a8f7c10106f947b64ae8874a3d7250c48f886ca3d307f4434889192ae22421aec6350d450d6e1ad835d08b1479e3af823106f9479621d87950775084610282110051478e27084a0a3c30e7c07285350216014403b84bca3bf0e6c0e18108a3bb347c3358bfaa3b708c433051d981ca14ca67fc7570eb233fa105c61d0ca5080e101820b0051) (ReplayFast.packedGroup 6 0xe6c23e534b8bce162a9a4c4cb098e24ec4a1895d123e21d44368119000a02329a3c4d502614a6e4ae88752536046a9a2c2c908860bfa9a1c4cb0992465c7cd92e123114d0600e92d0a67f007c09a533d8bde06aa126c24d204d416601c81e720b14cee154827aa6733cb40a38fe2a66f251c469530d851e0a347cc52ff91ae21ba976c17125d9352e26592fe849b352c275824d030a40aa94dc3a722d30bac349828321a30094055424d849a405a6f1c45303550936276916d09d6132c12690cd22d2112c49e894312be247c454886d05fe0b246f18ef3009602ac05892ff1f29378e12684eb219a45a44a089471222378c8c1844b09da45b449e895f11520c0c442918f1a9605c498482451f2a445c27280391d5604e4844c2a901393aae07c81a68f43251c444424d849a13b48b68d4b02e2063486887a108964a6c755813d26193aae26490891d561a9402580b1127a02ac4af82c9266722a417f530d89924c343528ef7265b012c990c0b125a14c362259320a537112c6a5817109da45b4178929b028e04f47a2529b8996132494d8f4525be422294dc4cb09924a6c3528f9901164c34433529b8996131c49d90c192ba21d408d82eb1eb30e9c113c6930506089c13f47a189da45b46a58171031a434426584c721823aec3d0804b05d602ac0588f5902824a6a487c95f121d09366a584ed22da132412686a5205d4cae9998302916b1a4c37a424d831a05c449e894112be251c44288a911a63f8c22582ff0606088c1268245116a04f47e748b5834e0f9c1f480f30666108c386c70d12b62284169470d918222d41af870d06914c8e0129306a1a313b4264919721a2422c352844b027a4c8649e930d92be2214976c6050355466e31684a49bc7131c9964d4ba02e13b48b6930d09d6132c2648de3261e466c77b8ef31df2352c77d93230c1e1fd477885db0bba4b842b78e79016602a40298534a337378c276916d09d64bb48cd918f23224c247ca80b326330bac05652ed89da13ac8b6930d26420bc43eb931901661c2c50c519b89da13ac8b6930d1bc64c84307919b016602b41759030a33713b4976919b12be1fd442d85db0bba135426c85730ec24cac7cc802d266b0bac057803f00c64cce1289192a657132426386a5261225047c98f45128e0514488932aa643434c8cd9319263a463c9848f94a63346649848f9ca337465c9848f9aa1a702cc97a801d0151378e276916d261a13ac26484c7264202149898de326323bdc99186a523363bc26f1c4eb1bc6434c8b49331927a257c47e932f8c0a13fa869cde321a61324276916d205e1a9422584c7127a25044af8947115224441818251230a4cb62ff9310a33717fc0a589412416162a869c4ed22da4c3499084e50ace434c8cd931f8d26136a869d31f0fea40c282cc2a90429378e276916d261a13ac86990c1219a43443fa893d1282257c4a388fd1222378c2ed85e109fd378e27590cd09da43443fa931f2196378c26384d509b215cc82c81452657163428882eb015e1be400e805524e21292994c5670bb54c86178932108964bb44af88a905fe4c9e1649325815a02bc02580c4a5db132449e86a525d94c8e7798ef91df64c762b387f526394c8627584ed0996132486990cd21a21fac3fa90cb263f159c98ec60b0bb545b6142931d22da45bc145931b22154c761428287051e44648cb931b85d61a4c92a53199eb24c4c75d53178bfa13fa98ac60909fd4c4e02580b101514c460a5858aa61f012c05b80a8a61b132481786a5127a257c985c8fd26014c260169158a60f0f9c982c3a726071a4c14153018c0613fa976cf990996219c976808b0096051c05480b7219d4bfe0a3808aa5fb15cc09852fb90de4be646b890509fd4bde2d292f39832023c4f851698992463c9799168a5eb1394059815f012d430626490cf21824bce14786a4a5e3176c65892ef8dc21c1a976c867127a13243528ef71f324bae0168088a5d313fc18192a1a59e240a8e5c8fd09fd456626492e29caf1d843ae85de9be31d843ae85d69bdb135c17281eb04f9339e0c8843f015d326e0f3802896870db4395866082f7021c432886712ba257c43a885b0232003403140d58c0a035426e85f7168605ec26f80571936061405480af017602dc164860309ba13847d991cb22b23c441489215238d326e30190e8989f02ec621c2e301552f460c292d4968717dc0bd84e909ba180c8c54973805a018a1d4c3b1026505ee06a817b07511fae86792e11eb10ea62fb83a88f4306140c690588753137427484ed0bc213548c487f50bb6061430290ca844f079c163417b81aa13542f0817b0bae1fd42ec84dd0c0a0ea20bdc60509ba03544b9822709be13b40bd83a90bee13748b991c921ce015c05480af053202ec05b82c922ae4ba478743a989da17dc0c290e682f713742f084d50fea176c1d485f70f4205040bd47a1830a063482e43a98bee0614861417b898e132c26a85e10fea176c0b8929b0222137427584ed099217dc3f582990d4a022c3d0886d10ca247c4ae88af10ea046c1d487f509ba021440484d70fd60a6435283c502f6061485c82eb10ff1bfc37a47eb830a43920bdc4d705fe0c0c16482230df20b4c25a88a511c625d43f58c9b168606d40b540d98236047406c887f02f52aa60f3828292e7137406a84e109da)) (q (ReplayFast.packedGroup 6 0x66c0c68b7d25e14cce27884e920794bc622584e505e24bc498f8706a5e34ccc4f6419b85e24d442ed80ad25e24bbc0cd5333a6da305a97cc4e90f4a40fa6bfcd7f09de13a42648fa1235a46a414887a525b24d226bfc4f109d20bc42b38fe5089635fc729ce431c8e3e941468d4b10da247c45782ff05924c940b8818d271e424a6bfc44b09e213a4264828f25f205c40c68e4f0f4a1a9449d893d1282250c4ae895f128e247c43a88a911a621b46a5830305fe35fc7a3813d0193088c27884cb098e0f9c1f483330706108c08c80c92461393e7d48e531c9e4e3c84b52f9851e112c17884f109d2132499285db05924be43d286a5127a257c99952f9890646e472886e925f11ece0ee84f109de13a43d98e432352391c8da90db0ace4c740b8818d21264e3c7ce8fa4a71f04f422584cb098e0a346a5886d10ca219c48f895d12be22bc43a888505fe0c0c08c811b034e088c21180c9071a48c61af923105a51ece0ee87b309de13a49c79036a72b119c397538f89ca13c42748567263e40f25bec13d1fa1066e5be8c1703364db60478b34a65713a47f247b389920a3c99586a51286247c43681dd0f664d2627784e91f42352c86b47b383ba0a3c264932b0d4a250c48f886d271e24f44af88a909d20bc49b6931d0f6605c40c8818d2692112c6a582ff1afa0b241dd8226a727352c79753499eb6416c0a09348a71f13c427490dd1a963e9a9b6c28f03ba13c427484dd26d94cae9c7879d03ba4cac9c653918c5a1a8a995c4e509e213a4995903ca71f077426e879d051e13c4274936d271b13bc2749036a6db159c2d7932b1f4e0bc486e844b1a9621b448f88af05fe0b249b6932490bf251c42f538b81f2019a9c4c175270f17bc9c2c0f903514e0e48788fc83bb077480b538182d2025a9bfc93d12be23f29bec86f11ae241495f535185920bfa995d31d031e4d4297ccc17058e0bac34981e705064c9437a818d23c9222e26e888aa3330944867516d873611f41b9810aa19f112c07c8303115601a64ab885d00cf01a400080669eb300b40448251242a219c164895f0156216c01f80629def0b2490a4eab86e611f2445c88b0b5138a628c85172669223622088029117146428b935e8fd7079c10d44678d2a136a126c6970d2a1cba0eed0270fd6093427684eb1d5622344458f590f3a02cc0c280ad0152015402984670f5638a4713919703ba4662233c1851c4638948c4918b03bb119c177860f0fea211c0ee83a306f922368c187ab231d222e1268eab09da45b43f592f902e2063444690cf230e465c22585ff02960bac976934111163bdc48f88af265522363d590cb210a04f4302888ca683012c05880aaa5f3093475584ed22da1fac98992f9219e461c77b844b2682464a9bdc2eb11694d06128830325424afa97cc7ab20514abe97a80b3268143362b392ae9d573aac866488da5da4be44465371920a4d8646b888ca6bf4cd426d53518ace182c3fa85a90bae4a563b09294a6870bac37c53358d221a3c3974eab8fd6159c7558f9d89ca4c7a755c4ed20611fae12684cb09924c347ce93511d5613b427587eb26864d840c2930f26be00b4044886712be216c9b892e126694dc617580af007e4da48c25361899613249b0536f830a228a7acc7a50f4e461a755d17d0f5645da3f5c24d1f3a4d4498682f10996131c27693430fd6112c0a38d4b10da2194433891f12ba257c4578875110a0bfc1648eab264a05c40c692ed0bfe42147ac811aa6a33e643d58f928fd7132c26487eb21954bb622581aa9f3b09347ce92ed219a409a99ec2832673009405752eda04e13b497687a5205d4bb60c29031263a40ca866c4eb20553e769868f9d1d563e4486491791a96051c225886d10ce247c4af88af110a0bfc164937b0156012c9a88eee9d574c3427590cd1f2a112c6a5814710da219c48f895f115e221417f82c925da02ac056804b02e23aac77952ed89d6433499e8f949f3b1374986824d0f3a0bc42b38f9d22fa3e4486487a51a96051c225918110da219c305891f12be16bc457888505fe0b2497690c9015602b402581711d563bba976c0c500964db40574f9d89ba4c3417884ed26724bb48678f99232e112c6a5886712be22149b780c51f3a4c64304817103554dbe867844b261a3e646a5886d123e22bc17f82c910ce257c442933900964dba976c4dd049a1e949b88f9da67213b4986824d0f3a3f8c7ce844b1a9621b4433891f12be22bc44282ff05924bb40565371849a1e9427684dd261a1e7417880c500963f8c9b88f9d8ace3e747cd860b263a4db42d7537188964ce49b88d4aa6f73e44864933d828e4cf29bcc2ff03560b249b9c171015d4cf617880c50096132c9b98f91219245e4045844b10da219c48f895f115e221417f82c9015e05c499e53738096132c27590cd26e63e529bbd37522fe13cc8bc537589da13ac8c853738896022c9b8c86d10ce247c4af88af110a0bfc164936fa5da02ba9b6c18d02c949f62b3931d24fa176a9b5c5710d22136a9b4c25100c54d9e2b98132a6cb07b414148a38c1e228a9b1c7fd0bb54d868c792e123054d7e26584c91cf23bdc9708ef0a6bb1fd437a535b8e7e1f62844c03921114d662b3931ea6af09147fa5355855249529a9c1e704f54d462f780f9035d4d3e0f38214a68f05449a38096a69b) (q (ReplayFast.packedGroup 6 0xeee19d8439077529965328147027a052c7a44a6594ca05340a28f3c94cb3d740a0905c929f112c4f649438e461a4433186f8927b0cec1dd491185d61a4c13e45358ec214d2469c44b05fd22be433895f10b61c3607c806083bb1a5c39740c983ba03243864875855248b2265c2a901b3079c14040c98192077427884ef09d203642658875030a05f48d5908f255e05148ce44cb8192036405981dd09e213bc27484cb0992131c43a8171030a05f48d591a9211e4abc597919d0f561a9494d893a90eb032406c80b303ba13c427480ad05d640f206cc0c903ba13bc274933301b205c40c2817d211e2cbc7d0814105e2132c263808b2182219211fc69304fd03660ee80c9266613bc274930f01b21ecc11f8e948f673cbc0a69034847f40dc81d931d207e2cbc3d293091e5d0366064930f03ba13a49998b2f09de132c26480d91cf63bfc781823f25c23bf211fd30f0996132498e8f070f4a4b7a06cc1dd0192036411f84e926662cbc26587b31f4a022c436891f115e235417f82c9015e00945be93068f67077406480d9047e13a49998b2f09921ecc2748b2f16f908fe2749333165e13bc265823f1f42022c436891f115e0c0c12891a6847f13a49998b2f099618342b3931d1cae08fc7228fa5011621b448f88af11aa0bfc16480af004a250c983423f89d22cbc264823f0f671a9449e894112be251c45488d305fe0b2499180ae847f13a43ce87a51ca2222a06cc0c9261e07742749333165e132c264894f01b239ec77e92e11e0503660ee80c9266613a4597930f129e13bc26584c90f660774064933309d22cbc987894f088a11242268443032a13bc26584c716fa24447218e471f4a46dc016936f011615cc4328867212625744af8a6510ea216c06c823f23f5244606481dd09d2132426386a5127a25044af894710b624bc48893091f3e16342888fa90c1e1fd49b784d50ae232b43ec87471f4609448fd802b094932b642387631f4609448fd86770056466a5bec4e9099632b43d58fa5005a022c433895f16fa46ba656c4e909963e7c016808b10ce257c8cf8b7d90b6229a4a7c44d09de13a44a78eff263a3c1a597c28f25e1253e27784e9206e1134274860d0ace4c7472b91b71f52394498489438f3a222a468c5030e5d229e12891fa8e1b13a480c40c983ba13a4064901889530b1c17583e98d262aa20cdc94f0e2103260ee84ef09d240dc254819b03ba13c427480c9234246d486d814b08964bc43868171031a424c1f488d1074e0bac349827f050600940558093263e175445348d18996131c46843e983ba13a4064819b09521c340c6909309e246d497890db089646840a587a7236e1fd41f488a79c9232b21f4c4e909e246d4175934107d11c3627484f1236a4bc486d93130e1a3c0a42ed2f316711c36274870d219d0fa678183e90e1b09448d743e98996131c18188a91156257c4ab887710ba047400291fa819312a40cd81dd12862cbc274818d019204f40a5908c81932cbc0c68171051e13a42649333114e1a9449d893d128225744af894710ea221445488d308960fa41f384f109d20bfc18181a705924d043868d4f01923ab2386c3830846088c19880f3048a1c32453c44b051e132c26387a50f56469484687f51976046c43a895d114e2df48cf4cbb9c6a32b61d382eb0d2632b25bec2ff06060b2412893411df92cbe2748b7d165d32b637c828303da07ac3314b7d829640d2597c44b051e13c427484c9195a2cbc98984e90f562df477e4cada626112c14784c923463c143d586a5127a25044af89471152234c17f830307ce0b2412283a7015e448c012933a965f1a944a0894711a62cba5bec28f09d246648cf4b2f87ce29961d3897785d61a4c99e4943a6560772254c19b03ba13bc27484cb099212a43d9d19d1f424b848d444a983ba13a40cd84a9089613c41788e5303ba13a40cd84a909e2132414787b302e206344bb87ab0d4a250c48f886d272525de7198e2f1f3e4e3c84647b383ba13a4278819b0f660bc4440c2eb2649208649088808f67132c26491a325c23e9a254c4cb0992436c86a92e11eb5066e0cd8d4b0c3207742548d7e8dbf151459744a983ba066c6a5932b0bc213a425486df031a2df236fc139051e112c2b381dd09d2132472b903f0f4a1a9449e895f12ee20843ee85df16fa1f6c06780cb0a6912a60ee819b0f66352c17884832656112c2b384e509e213a49a48a650b9a32b459a8b2f09b612a436f8b32995b139427485a5207e1e9465f8cad09b612a436f8cba94cb112c2b382f1090613949898e5714ca2cd426d92ef0dc61a442ef80af00a614d438c85030fa616c2532c28f0896041c53287a525ed299678380f914ca023c4d34d4b83ba066c305938c8f67178427482f11fca112c7278fa5051a051c3d98d4a9c9f13a427885e125f2182c7f2844b05e21324147935102e2063472787a50d4a24f44a1895f123e22144368d4b25da4db609e8f46a6a3120c9929351028e3cba9a8c2eb269346e438387a5166a169465f52f989de13a41788fa12352435c148814708964d243d9c86d10ce247c4af88af110a0bfc0d582c902e24c920cdc1dd0f664e340cd8d7ea5e30a14143931b224123461f3811b23da23426bfc4e92075066e2b38d7f09ca0bc424184e909920a3c995844b25f21a9449e895f1152) (ReplayFast.packedGroup 6 0x2baa12c5750e5d508e7818088a8430bac92b541f89c61b04a0ec7c92536136aa0dd4191c8d4fe634382b727f1506678192eaa82f139c01980bd11ef0ac404c477b8ef6235c47b54158a422f129fac2ab27e94f7601b93dca8271ef439752c389c61ff63e186c081871bf434380c300a2137c01b84c327ba127c03e84bb0206040492892c30ffa0b8437a49478186014426f803709864f7495a849f00fa18ec12d8661128d5046252940f87261d441a940c181820af4916540d848a4bc2a05c03d0c8a1292a04c84d10961e244035407815606cc057540588761e5440354038c3e198245fc929117d500616482fca7ff02a4029837ca7fb140c29953fb8d0e4fe637e86c4a7ef0b6492b53f5807a191434681e727ce087410c93f387260d4a9f8c55f02394fbe2ac8588a3df040c8f753cd8ab24f329f6d2ff010d251e4a384bea7d710dc49e53e9923a23aa901c1270aea15dc9018280a7cf137c32086c90e9212920f9c67503e619c29f2c7490fa94f8e4728858a7c31b242d384a4a7bf141c06853dd8986014403d53db8f320eea9ecc0e701d600a29ebc79d0d4d4f563d186a8a7a718d433953d1893e4f3e3a68648a79b178c2c453cb8c5a144425253c980a200a29e3c0d100514f163d186a4a78700bc1228062a783148442c88e5095d4efe06093bea483138492053bf854648b29dec14301154eee0cd8926a77311649dbc8cb11b54ed616c80aca767015c16480aea763157c08d53af88f61bfc1954975919e25d29d6c65b0c554eae35293a9899e162a9d3c02104f94e9631f86470e5d228e2b988a291c3238438853a38fea21229d0c5e30b1512ce32584b2a73f00dc02884c300f9492e8f6855f249604629bad1ed0abe0474925c0171181484632784b0a3c312c48cdc6d9129223b2560c8cf07552af6016808692f30a44975496d8176259617180ac92c7015c968495f80ae02ba4aec767186d256e29084ae92af015c054495589ba4ad24a9c05126c92546271924a9297012c90849438e3a250a4a3c50323c124e62749308917713a427c4197832e22ea105c757041524de3ae8abc926b153456046558eae195232bc7570cad19663ab86588ca71d5c329476b8ea61daa3f4c7550fd11f9e3aa87e689671224259411f8106047a08bc083022d0476041811c8237020c08d44ad891212b2258c489096124863348ce28233020c08c434586620d121a4c331069112be24484ae810f0204043408b8102022a046c081011923e68cd88e389d24dd2467c8e3119d229647188a491af256c47c487192b621c244ac8d7112923164af88c4911f257c44748f3924223ca43cc92110f124964a589249137252c44d419b92ca066a47ac96511e9248e4b28962923f259449148cb92ca232a44ec96d113921ee4b6887a91ab247c46a40dd928e0372498c94712f1245e4ab8930920f255c48348e992ae23a2460c95d1181006e4ae801a9217257448b471192aa1c42484c9530e2123e64a887108d0b24e434248f7926e1a1247ac9350d091596484856491e7242c2b244d391ee134a478c8f509a5231647984d2918723e426948c191e2134a1afc8c506bd22fe461835e90e323041af484f917e0d7a06ec87101b9006e427801aa56b00dc250528f8ebe4a3a938c50b256949663ae9258a4db1d7c93652358ebe49c218ec82f0639487e3ad921ea4331d6c90c521b8eb648d2558c75b1561476e3af921a84d71d7c13547ff8eba1ffa403c75d100d20063ae88008ee71d6c3b9476f8eb61dba402c75d1009034619f80d086a70ce41a946638ebe198a333c75f0ccd197e3af865ea3b31d7c8ed46618ebe1982332c75f0cc92d0e3b091d88a631d8429845398ec214e2299c7610a6514de3b085368e431c845a152578556495a67fc75319fd4e7605d939b85b24e660be80aca72f14442d553938176015c8fc491d928e24729c7c29f24a94e3601e84dd0a324dde32384a4a53715ac94d536d8ece285a9b2c0351935188e31180289293247c4a4535b89ba4d4626284a0a6930a7c16c81e704f6495434b83bb01591b6e3f086daa597159c30692caa67b19ec16486d8a6771e3c140404f809a013a984c08126114c8e05e9322809f013c1be53338cf61b6a995c79d0c5a1aa2921c0c124854c8e272815f263b00cc04b5309805a4c22431c8d710c54c26043886f90de235c48284f8a60f05543ed52f98be213ea97bc69305b609f2979c7ab0b154bc60228972a5df03e42fd81ae843f01143864217843e008410b42ed80aa0bb405552df8a0a15e2957c18906f94a6e2b4872ea3cb47949bd519ba6ee13bc27891aaa0b7416c0a3936ca0b73d6c0a0905a918f0d7c47188c6911321249ad884a90ef257c43b485f90be22228ccc2a92635433e86781450296416a867d0d5027a4232860c69526c941761be805505ca02ba82bc885035d38d62b9818d1c693d267a48f571e8604fc7c44f499e9204ec0a4907e9e93430c0a190569e7b09440334f0390b6219e4af88669ca708341324e5181f2041c4d74e4f88a64092724c03d0941391e01688a69c8b0cec8f24e438a92163271ac1311c67008c0544e2f8f26200a6bfc7ab0d49353e01682510112300e909830282f700b40bd4c0198022fbc4088c029a9709c426d4cbba4260bfa656c2e706f92df63fb82ef0de92cbe3b080530a6d)))) (q (q (ReplayFast.packedGroup 6 0x539474e4bc9898a0994ad2892fab4e24bc4338bc9011239b25e4d5a90c6a092c5e455a9a5d63c9aad3c6710cea18d474682511fe15696ad180892092219c47e959f2071568e2628fb51f2e148467c8fa2ab4313643af875d0df144e617585690ada136413e827f004a0cf40f680ab015e06f49ed87c7083216b43a8929b24be1d6c423510f8ea20d5266cccd91f1a565c87ec299052e43f27c6cf8d22720a4c8834f8d851a0a248874cd99e52565c7c682871ee9334e3df874d0b592a9e21e843926052a863bc954b0f5e248c4b74a9f953e334c5508541154d334e2a2854319b12a7e6658a9f0a9a334a22ec2f704461172acfc5eb2b3b13ac27e4a2395da2ba42a68a22ab3700d403a87eaab3309441238ed4ab2f0a44145828f1ed5565626c84d50df61b023b5c7330ed5564e57d854d144956462a68a5cab1f1d7c3ae86f0ab1b136426a809d00420a02ac5c2ff019253a696794e8ab13148467cc5eb19952b965778ae307962b92678d30321820cf494d4ced8dde1b9c4214aad955a24d4674cce90a8614fc6784ce999da152467c49358a9624d42a28ce8ab0f2f3466e866f19c556162908f7eab0715ac2b684d505d654b4ac093db044e4c0c01092f4ab0307642178976aaff19ec27688c0aafb202430d557b82e214742e354fda9fa13eaabcc2910d4955de0a1855f023155d690685888b67156427588c48b5b16b426a85b2aae717dc27b557182760a44045556f80f601f411691f6aadb1e840d4556b873e099a96cd2d9011955a601b84c31295559e15895658d1a0a02ab1c4d709aa0ec4ab0c1352abf009c140555d808a12ba365c3b102691b0e36184d70d95556e11a86608f1b1e2c3c684daaab30bbc0c180acaaaf137426d5555a49e487425155539096212439f8ab0a9cf00c431a94e6aaa31a4c9c7442f885e24f2aa7c1930366553602b80aaaa971de43f355498e961e3c49e8363086e495c1a85547883e1162aa2c1230775550e27584f525261702aa0c6870d8d1e263c48802a69715649a5553f8ace136a9adc03d26b554f60188297011154ee37e86f2a85b0224007942caa7313b427c5537852e54d631a91e8a9f31224a7c55338c9e54aaa96c2d90d26313c4b684db004a05f4a965531808a54bea949210aa5b4f6c981552b8ce621444765349a73a4d22a94d4ed1175549e0a494eb29f554962208806aa4717f427a53bba776194aa90c79d0b51547e460893b0d49489601c9224912f225c45b551d8ace1762a8dc4d90d8954660aa856d0b55545e26c85aaaa2b5444a89d2a929f55446016950f8292021aa86d2a5043d542ea7984f689a7134c9058586a89b1b2c362878b289954260c280a8aa0f06140ed550190ce540447e84f6aa0b1a2c34495038a32145c3975501808a219443488e5254a12bc2a18060a9ff11ec19654fd918223eaa7dc5ff09ed225644a8944a9f3484433d88f0a9ef23ec27a54f5805e51e445d94f390c62412a78c7f50bb953be3e185a8a6b719149ad54ed91d223faa1dc6870dfa0b8c176943b0d8953ae9548086a9d3240c27c54e78d4647ac04454e5805a538e45d94e1a5520222a6fc55f118953760c2896ca9b7187c25e54d98c1616baa6bc6870de951063499440a9ab13148f148f789ce23daa69c18f015152ee2b894baa9a315c42b794be91874af446148f191d223c24a5c051097a252c25d54b5806652d204bc4e502b2025a3b5c3870ed5533e33084c0a99b16bc2d587490f161cbaa65c2d9016a02aa21dc79508762002a64c18d2625531e15e80988f3752fc1dc879aa98b140c28d485f90be06a2a61c5770aea52faa60c03b29671384a5954bf8c7619043974965816a2592a5ec763074952ee34b84daa97314ec25742a382b20a8aa59c0b529650a8e151809ca96f148466854b5817e52ce1518098a96314842e154af8c5a47a2a56c0ed0a6d47e602591f8a957192c36b54a98c42529e3a38648a94b159c90354a389e62302a50c13b0ac605d42e18919123621dc4748119001a12baa4fc171074e045a656c2e51959527629f81a8a937063c0c8837ca933142c29a53ef8bd24fba8fcc0b923f1525ea4a821ea783087c02284ef2781525642d8867157914b6296850ea92714ac2875491919e1c42a47c1750ac60462a46cbbb0981522e029805506f94fe626f93f8a91300f426a85770aea4e94252521189e24842957c18b255d521ea2784daa90b186c5085483804a086aa40c7f50c3551fe02d837ca8fb19ec351547b8d0e47fa9fcc64527f151e612591faa8ef1a4c8ff5475807651ce15892baa8e309f4010809ca8df00cc05e8096a8db139c1618039013951ae1448088a8d307b431554678a425142a32c5210c9e333aa31c39904c5251e3c783ba8187030c4a354618a0e146aa2fc185261d517605b82ed25824c3aa2dc0b728b3012c96854578c9619caa2ac6110b5d514e32584c0a8a313c432784aca89f1a2ca26c6890e5d50f6271943ca8971d441a854498e9e0d5aa23c2e7015d511643492a525e1510e94d872f0d16136aa20c2eb050550fe26f84daa87b1b1436487c30e1150ee91a86f2a8730a943624e4989be3922a1bc027043139263228e48a8330a24122941925e150d61cb8352a86715ac2b6893ca8630a24122942fa5d650b67818972a8571a34152827ca853003c8f4542782fa) (q (ReplayFast.packedGroup 6 0x156497955c5a6fe1a8aae1c1e707620a02ae0c045096156fe0838aa4ab7b0a4404455bb8c76190494d85a8ab73132414b86a2ab570a448ac40b9817240f2ad4c02d0292525aa65c0f9135151fe0768532a7db162c9f689149b8f033c28748618e92146a05cc4eb28fe02e48098861050a371c79c82910512414c800868d09be00f432289c7287e4f9c28285670a35371e05c901309d240c4275947f2b6e3fbc6e395a92996396e30280f91cb613fa6e3c861050a252e058922c90c302e480984e9206213aca3f8dc72b563ce401d95b71fde218474f84c30162252a430c057299603e44308066ab6f02ccad9c18512ad218643092a5259e23fc17e84ff0592181405580b31fdd532e1289050817313a48188057017256aca6540b989d240c402b80b92997532c79c40b9850a13a4818805709d651fc26380b920020a5c018905327261a3416c8fef015e09fc0b8818d074e56cc7ed55b5a52e021a05cc28509d240c402b84eb28fe131c9c981e705b23fbc05580af04f602e40b8818d074e56a47ed802d2b6704ec0439297023556c63e286c2a9df159c30594eeab5f0524abad575011556ae275947f09d240c402b95ab1d3e130c25d852f0a5612f401b945f1fde18145dd84ff005223f40688867031a022c057814923b6255482355ab805a022443388fd09d240c402b84eb28fe56ac0c28957015e02ec1649013242a4142ad5d32f1fdd56a674a84ed1d3d51fe81b84ed2099016602c947eab4b138424f55a3a55222ea038c071257156860c68136ab1301cc0e0810689fb180c27e55858ace175aac1c03b0949560602188bc984330bc2a58c20a9c31fac163536589ee0a14a705221920213da72dd4f300cd33fe02b84ba99e313742524ced896253b427c4cd3862a120a64cc60509ed3256a41807899270f044ed4c7189ba319e01b84a49893152c507406980d221a2623c2a90131304e149808c981f137424e4c058f921efc82a4bc58b9e11044024bc389ca058c04e47538ea60e3c0698870977314cc5564b5fa74a271e01e84a492b30f641ef83cd18b92296452892f16120efc586492f914a0f0c1e48c06914b2c2c60283d5181d228619d83392b5521feac28f7887e3058420b42cf859e306460683bf18250b3e1678c0f0796301a167c3c507ae30120ddce450de9042e91088de80df334c638892f09b206ec2cb8519059e126c037836907364a6c42688470dca51a2037c1bb059e126c00e8c710b2e14640378cd3125e1364085837706f64a6ca348ced1cb50b3e0dd85190b2e01bc638892f059e4b4c23c810b06f644e406f42cf90fe334c0dd851918e2165c2b3892f24a201bc2b5856d09b2202436695a119e244e494d958301be09f41de847302160a141f8884d108e0dfc1cf86e528d2125425c82cf138e159cad495a52b450b3e0ca81b9059d1dae16988a512550b3e1678c4d1892150462342cf99fe0b3c3b582f7192a32642a08c928ed72d7c5dc8ba9178a2f2c21495470662036c1148bc2859f33fc1678b5f17522f145e584290662036c11482d0859f088c16788a1113a256446c845f18ce326464b866d0ed521fe0dd85190b2e1664638892f0ad615b426a803b248202740e682ad108e4b4cac1875d19e106ee0dd85ad02be56020ddc1bb05d300ec97a40e39c8a1be206fc0e301be00a20ddccd30f7e1f0cad685690ad615b426c84d5037612949b293a505d656820ddc7bf0f8615ac2b684d9004200f40dd875f05d233c413e8e4510fe0b1a174c2db05d20b1c49e8280a6cb19240f6861f037706ec37886f31c8a56220ddc6ff104a0b1c37c828105d224f2037c92f0ad215b426a9323020200dc06881bb094a127c0379365005207b4ac087c30f7e1922ac0d5ad18e224bc2b5856d0b5a5604ac181c3109a4b4c37d8226837715b42b4892f0202034401b810319a631c42cb85192b5e211c0dd930eab5f1d743fb9139009e00a2669c33b0e360bac66955ad82c21f1c2d655ab82c211cc3e38414ab2b091c5f94c7198e22ef44974c718ad615b426c84d50f7e1d0c63885acab130a0416d82c690df21bc04455839c8a10bc423558188f61bfc426552d8df65502497c4d509b215b42b5892f18e305840af8c70a82b21bc04549f981d200a24e3c9f9138e19b44fe51e58a66130289cc33d03da4a6a67cc1e7006a086a669d5a119e131c617594072a5a007401280570096015413e93030676391449e91e50df20d8c37d9235058e198c1348bc984361c5c1a9492f8ad615b417595a1125e560cac087c32b2a4f6c6698cf0925f44e40ca84730f8e077c0ec85ad016e027c0c085190f8e0a8415682a7055e0bacad082850ad2159c4048cf106760fc4139929b179214ccad38265098a24bcad1941518e23e447d08f6f0a42092c5e24c71ab122a7c2f58cf90ee631245e38c71192a1d64291837f06621172ac4cf7329ea3e52a0ace7f1cf2562473d492f8ad2159c29995a7098a099449795a92b563b6c77f8eef1d9e091ca0a55ab8ace131454f882919ae17ac74c55a9898a3c0478995891de924be2b485670a66569c49795a5805a159cad255a78cb61302497c56904ca00b42d6856d09b213140688029093651a432586e5109a1d8c49795a697930bac2b4856d0ace136442386f90ec6192c30f865b0a720344014802b17923cdcad3d02f2076) (ReplayFast.packedGroup 6 0x5c5e19c833d04395c562e984c0ae27051c0a690d4a9a7014ca6957118abe050c2c5570f88de1062b86c4d509b21b1ab85c75f0ec25c2602b84c0ae0f05f40995705828e406ab81cfe7029a3f82b80d0c7029a439ab7fc1411d115bf627684fcadf7157c2ac8eb0adf313b427591be9df313b42748ef8adef17942fe8f1881d702ec17193ff2ab21a1c37e86f501d60ca4393847b100550e63469438adeb43ec2f890eea1e317942fe90f0ade71d7c26056f1857658e2a21c4e328855bbe0a493eeaddb138c36084d90b515bae38082e30d0e4d72b74c56311815b9e2af8559211d5b9634682d904fd5b8e34682d92ba55b8619f833b026902e627680b8adbf17cc30491c0adbb13ac97c56db8d1a1b02491c1710fba171244fc923113d5b660aa817d1c661f6ab6bc25f00f15b5632795fca84b15dca1253eb85024fac13e5549843a552436456d390ce5b32aafc68d2abd5b46013812ead9f135426c86c8ad9b23f4ace56c1a556021a9ffc1850159479e1a5821686a31d3c1a84327a5824ffa075c2e30d0e5b0462186f5064e0ca405680eb08820e648f356cb8c3216bab64c76101da0df2b63c4e30f9e058486646db89e61b6ab30d67511f51b4e26486d28ef320343bc55dd8532577222ec38908b9480e26c9202a94313bca50537581064dd2925c083249557b6942966092b3050caf6492f92b224bab62c4e929f5539e14b94e6ad8713b4a9152e181024b823fcc60f0ff143f614890fc926b03c449a406f8c2201ba9a4c0bb26915b06171953aad330abcb4c569789ce5a5a9a3c0b3268d576633595d8abbf1cccaef55c3854e570ab5fc7430ee556b630895acaa930fd4aa448a382fe228a105c66b041558962729624acab1004b2a55cf8d1a573aad2c03b2b49560e2709582a8d31a54a34510f872a443ab5ec0e5252949c63b0927094431d043b8434d8e5e0d3410e4a1f943e27cc40c8a20ac73138cb1c56bb8ada136a94bd297022d5ae62b681550b5d5ade22982fead6b1a3436356b38ab2170ab58c67b0db1557e1d8955f025d1b4e2ac85e50da65674b57d2930b895ab616d95d2ad570cdc19993f0a4f349e437856a98c3e4762b53c5670c1a16aab52c4e124495a8e2ff8588a57700ec95d56a189864ad2b4fc56b297d5a7627495c0ad3715b40ad85b0875f0a841d782d704f55a6634683af04fd5a5e1628098ad2b17bc29084ef0b855a4ea7d92a92c5d5a463278a12ad1f13b464c5581ab02236422c568d8b26136ab33c4eb2ccd5a2e28e8552ad1315642c5568785861b22b42c0b518855a0e12880090022018ab40c02f048a57dab3fc7430edd017e02f967d801e07f2b3dc5170b224d7ab3cc62d28f959de0168f03852e586a723c02d1c8e3c0cade56758912156427788c0ace71bcc37b84410d22173c4015671808a256ab37c04510ca23944ad52218b1213ac9059220acdb02ecad9566b8d1a09f2a05c4df281559a601b84c3093d4f6e09593daaccf17cc27b55378a0614c2a51c559294550b6a9b8297006250b2b32c2890119250e4a1893c92eb109c3c283ab12ea1f9a4adc4ef12b5598e26f8648acc320149378435082d597e37684daaaa30b6caa84f498e760d1a532ca651e914ace3a892b2acbb232492d565b919222c2b2ccfcb02863ca212ac22304a9595e39c8346acab0e44b29c74b06a159460b09644ac9f1cfc3b7564da5220d1ab25c43f100921563a08bbc8ef31de421088b1116621544b588db12d21fa422c85e90f5d592630681d8ac8f18f436255ed8abe57b494b808aac8b1f1c2d743978e8a0e5ab21c10f23e10e5e1cb8772ac830e5c3a28350ac7f1d4493d563d8e0258ee3e286c6ac731f3c36352a7873a20ac953534782fa38cc9a356378606484c04556358e862ef23fcc7f9030e176ab19c403090558c695082fea9631564a58562f8292022ab16c0350696097c10a562b85fa0e2417f5629855a2f0ab13c28711a558960b1960eac47056404e5621851a05340455601ac021542a35c03128d5587e142931a8d9715b4365561d805a586e044886711fa54e23e6c7cd0e5d0ea62b6815b075158661be8cad075e09eaac0c0412b01585e02b8028ac2b0a1cae5560f8072583ab09c039057e0262b08c44b25dd583e15f809cac1b4a9447f932eac1753cc27f560991fe4a949c555f7808a57dc45d56078d261be2af5c057120657ac4a484cf0dad581617180b52a9952163d39484ac070b8caa65601920e23faaffc025177612f2a3cc02f28f157f627895c0a33713c48cd95c0a7c7187c32f4065a7c60192afdc27b2bf3009c09a55f7a9e6018aafac8bb29e64bc2168c41d05a147ee02291fb27c64842af9c4e502b24c72af8c14b25d957be1539254abdb050c08c520da41a022a321c2c10d1a570a31ec6430c7a1cbaaf5c90311f6252448585c50b8205c428e80af09820b2432586dcabd307240db8956abcf02bc0df80aaab3b1794ace55e589f2035427f55e388e611bc384551b89aa546aaf0c0370945577e1c38348abbb1eac33d92d8abb70ccc21288c6abb3089432ac61d0ca9575e20287d6abab13b427d55d3876209faae8c6430c7a4a6aae7c2ab01b152ce34384e32a7e38bc26d53a7816a0b649d38099003a02aa9d3c2d909ae4e9ca5955cd89ce0b1404d55cb88960c0aae4c55f027e0462ae3c14b0bd2))) (q (ReplayFast.packedGroup 6 0x4f448c891b10ee23a4c308118b10f370c6e0837ca8570b64a1558858fc23412c41c64f31031d9c68f4c358bfe17947af4c3389da13ac7dc4b9b98662e6c3368c34b0a70524c2957ff85b25ffac10c17d30414a1e38c9286a3cb1cb439091e4a4eb166c3644fd3a4ea05040a68fd2b0ff04ec7ec587d8d162002c3dd26308250cb615d832cb0f303b4260570582925c12196c701065961de4729450afe71f3cbf958758b9a14ca3e6c7bb0f995b7e2ff96deb0e718048ce58719fc604ec7e7586f829240d2c36c2a104f961ae1eb8b14b07f60fc7454ea39d46052409d8eaeb0d3338c66f866d17995bfeb7f8e90b0cf052482258659fda051c81058639fe6051c7ee5861801a256ac2fc149203557ee1d895faadef03e47f6533ba6764faa788d6f71e1217c4788585d854a1b1ac2dc2bb0d861f2ca26550189d25402ad8c2bb2b61616626c85b0b0af07ac14158558f4e163ac29c13b21394186872814320c16146043984f90ce23f464c42d785ae5a62431c8630e1961363e784e30d913a8e7518ebeb0971f845ff5849895e01244275719b03a4dfcb7e4471ae324062196c4710659611e19c833d042961160c680a8b0871a4c9075841819e0772c1fc1471d211b2e0ad86cab07b052474b55f98762574c13d84d92bf160ee232832ab07305247fc583785b64c0a457c8af010d60d616c9562b0671f1c0b258318fea22d616d88b4a6734ce497b54378566056ca1b87dab05f2394432582d85b2257ac15c4f909fe13b4c125829810e04ec74895631d11609e2388324b04b1814763530b90ce4c2ac11c17d026d60860a981d4b03f0cec19e8282a81305340a0908c95635024aa98ab10e2a201ac0ec7a52edd606eb5898199292605e4819538b02b08ecafa58138176604616c93fe864702ec9a4846f05b20c8ac07c7a32edd603632d9468b0170a8497b4d5980a212fa6abcd591aae0df25accb3510322d6216ac25705aa0c8ac04c67b0d41601e3ae86f6b00b05c408b5727ae4e54e2c01c64b2d6160062678586afff0a8419157fd8f4a2862774c5591dd1212e3ad875d10955fee0bf81532ff30ec49b355dd829a5772bfbd52503b10b8617087f70ded223626d86f52a7e15ac44657f58eaa1d5c36b57f38ada056c2d74e25ae1638920eec28321820772bf8c2971fe15fbe05c84f8afdb04ec83157eb9c8a25da034c24500d251aabf4c03f0e195f9e2f79742a93b14eca4e57e5995a02aabf1c5e92d115f861649216afbf13ac82557dd91fa219ca358ffeafb723f4acf57d9809602dcb6b945cafaf0a247ff572582aa5c92a4fc95f293e09eabeac0c512c55f4e0aa856d2e0d5ba627796e8af8b09448fd55b5827656d4be257cdaf9a09f2be8c453035d5f3e0f48028af9b0ec416357cb827640dc0c68fd08ac31a0c2b088c0af9308d433257c78ada04dabe2c13b291d5ac627696b0af872394b4e57c182c216b2954c8bb255251aabdfc69704f95eb60be97b4a3a713ac8e95347af5a4d1abdec4f32dd15eee306856726c55ee63ce8414af6f061405757b5ab860ec40a984d902655ece0be92d4af634b7435457af8a3a05c4b5957ad803a02cc0be80a8af5717dcbaa94f789da53dabd4d59f29da256abd3d37f09e95e963b0875d0bb95e8e14787ab0d515e8605982eb27fd5e7e327867281c70bac0f380e326355e760c2979b85d6257abccc7ab028a162abcbc17d260d5e5647f959eadaf00d408196d6af274dfc3545791a8be3ccabc7c00d0e195e3622690deaf1721dca4757898cf613c446057878cf613c4462551f851e1eaca8f5785886a2012071c2a701c64c0a4fec10d074627f2bc1c1750ac61712bc0d50b043d5dfe32e84c092470bac9bd8923015d5df600594a2aef70a3cae5577983d218aabbbc1a116014dce01f9372aeab020cbaa57758bca3b02a6cc56729b1046e0b8811aaee70a3cbb8c7ab2edf19ec35252e580720aa4972576d8cf24d52bb5c60b0b515da614787ab2757052c9d557678a7e12b2bb2c6ef09815d8e1479678aec3066c493820aac135824a9c575f83ce0a9c1a5821caeb75d6ca9c575d91765d6ea8688feaeb31d743af82eb2c0d4c1601380c726095d5e29e8670aeab157cabf5753819600a2ba8c339067a086a623c5ff22a1102601980b1188d0d3e00295c8841308241c98409069d5d3e1569020ae9b13e4ba5d2a105f9311e2728c46ae93012c96a57478a4212b2ba2c25f04b20df2ba1c52111215d0617c82f51745234e14788d2ae7f06347af572181ce5c82b9ec17525d95cee153931aae73185466b53b382e24ecab9bc02704290ea60c683a8ae6b28240398abaa5db04f4976573385de257a6bfc28f1afd38ce0c68e33026d5cc69388028a60b4c1408f572f8abe5cbaa8fc67b2a3d51c62728163055a51c202fd2a500bd5cbe09f8588ac471394b11572d85de5cae0c880aeaac7079cab157298106157ca7d9727aafe23eaac6d4fb249623ea048c573031a0bac05780ad004604c4048931eaac70ec4153827aa67f079c9e3489182ea158c2e140139122004c0fe409d855a0ec40ab95632b1a4cfc04e57258ada04cab74c0832dd1105e1d88416ae47533426d5721887204a40c9571f88a60c0aae2d5c52ccd5c7627296baae37051c0d55719828e3f92934c04b006a4b6a439c87324d23f4aa1bc01f286d) (q (ReplayFast.packedGroup 6 0x4b84a7d82971d2223f447d8e8d10ce0b64ab180871d120024baa45bd80ae5c2c8fc8d2f0c0a575447e886710ee54f474685bd027260fc09d8e89031a4d9c9e087db076a50dc06793a48b7b47e4043808b000a0a1414c8e9105b20ea40f3949f1d1111c60cf831f23f239b433d91f901025a3c47e88fb10ce3a642388e97307a528c004808688e347e4b4788fd10ce3a6443b85bd307e04ec23845bda3f2021c04580050532523c7488471abf63a220cfc057063e13b433d86990d9a47e42de8107113a181407c84f7120623fc4828949254a241c9b0806704763cd41258a291e4e11c4b5886d705921f740cf9261144e29160c68f22833f04e479a84dd0ace555c0cf8171031a06b47918443027a29142eb8f2b0c160acc3818324861b0c344af489d805a47e402b810709da19ec34c86cd0c0a03e427b886f11fa240c47f8905050a0a644338949254a241c9b08abd2716289c0b8818d313628a4b5886d7085622722dec31f00ae13b433d91f9020e1814aea88fd120623ec47f894912164a944838c0f1ac23ccc07c80671e6a092c7938a290dae11c43f08139144e3cec2de86151e6226044c185b28b7b5ac416484ed007a47e408380572e161b3426e85bd266613045dd802901ce5c8499f819306e24f1a99fcbbb271a6102999c1710a3a12d407685c315862b449fe8557107216c2607c6052baa23f4433802d2a222af40448147052e303c439901b306a3fe2607c6052baa23f495189031292219c0168abd01120a5c1428147120a4d8447f92a500ae13b433d86990d9a303c260864b2d621b5c164842b12be05c407c889d85920bc40d68067088608ec1118389064a0b34381889d1012236422b4c0fa3f2041c607853301da03e45134c0f89ba04e428485030b6216ac3ce86190d421f1c31689c730c529162b3851d0b9a4e5c2a84a298c9619b4b4584c0944f255c4af830d061629140cc8a9c8b7b015c34c86cd19fe12f4aff92710c9600a4b58803d0592303ca3f895e88e35754481890526c225240d493b32d610c7e33d80650d9a47e48138f2f1d2a11c408380f90b7a40d4c37951110d61e8418f45bda3f23a5481c805701f216d4a738ff7007a00b46db8dbb09ba159c26d819f02e25f2c0c6818f010e21b443592bd0f4206a42f095210a2e4cfa238d1f91d2a0194813903708e261bc2de4471a06e47e474a8065204e11c42dec4f3005a020433d808710da2194434886b12924a943d0870d270e00440b888c112be16f41649332863f60b48fc81070d321b341788171031a069c0b389a3014628a420e8a350e060c7c18c8809144a289c1c482230532115c08582cc833f015c4ab895f27820b74186830b14be1894568819f0cd619b45628acf15ae182c90c46258c4a1982607c7190e52140c3248c0eb05f17ec43587a1305d11c6238813b2bf63f42c17c1a9302f05c4c16575bb06616a20cfca9d033e2912b66c1f503e251f2afdc2d9054257ea8cdc03129c523be0a3984f011523b613593e31776086244fc5b32d99218ea3e92bd302d0196a60975b1e5e5d6c03298ba8f07131424f4671831a02ba032c02d008a5d6c03291f905e260bc33890392daa218c47746718af6020427884a721b2193cb6a88e711da4a8c4a4885126b6436c33d98b723361b5c2158783319a18b4c0486710ce61a8c398880b04860a643d7889f059963362629828b05f5d6c7f29039206a5b54c179510b05300f426e84a0afe715cc0c685d8aeb747e4bad8e6d2a623cd2a90c4dd271a00f4678862d0c7e1a8494d9520aeb701948fc975b2fe6632c27888bb11fa240c47d88671292239474d8e9d0c9e624c908867b0db20a6400082c93051632e25398c9898a3922c63c79d0b1d603ec1e8e972a26022abf9c4f12f0300b4bc0575ba3f23a2ca988feaadc7138cbf9406580ca3fdc8fc8e8d1e4e13c401697811fb90196b71975b00c95b0eb61937f301d5a7e2b4969eaeb75d6c8fd8fea91d323a4b385501aa020222badc02f2eb501960328fe4aed7159cbb558c585b20a841d8827aa78302bc18380a880cb5b8c0328f2f005e087c42d903510ce5442032d6e3005e03e403298c5005e4f04a5291a6b18b3cbcc57903ab1871a34a1f56e3adc662fe8fc8e6cadc762ecc5f96e323f23a2ab71c031318613c415d803123f213e447e8867010e04ecb718e88b18713c48fc983f30a163061d890d104f562fe8fc8e6d23f23a7401898beaf031814bc058bf852e538ac5ec4f10a4259c43f088eb123a1702a63c4e7298d62ee8fc8e94a3f700bc8fd58b985765b8ac5bc04529f313c4a7c51fb849647eac5ac4890ab223c64789670b15f00bcc5755fd8f466022a95c64f049618d4a9595fc80cb01141258065242162ce1d8816eb1631eac2c755fb8ada056cafd58af843e0a5ca114323853e0c8ac56d4c11ec962aea608f38912b2254351556d90d61814ab658a9809600dc96d58a789e21f842f685210b8d5b9615296e4b14b0ecca5f4c138062304ac51c9012b394f1e3308bbb0e524f1ac50c6651425627e3b38d0cb13b15144d6589b810e04ec7eb5899b12a3ccac47c4ed311d625ec278088b12b23a4a33579591ca519a474c8e92f29624e276886f31230004a97588f806221ba5cdc635173562360728536b1174dfca3e58898ce6618648b88fe923714840ba88910ac6) (ReplayFast.packedGroup 6 0x17bcb9e4e0d805a0232704c1572c1d37ee27194ee9bef012c05746278466189c3314de1811621b443592bd24161a9e9d486a690f302f492047438e8653120a7c347029e21e445c4b29833a551a58ec385069124be3ab861d2ec12296452892f16522c6c1e08b1c96530f4c1e38b289b9b1374a9f4dc1815610f40544dbf9fd6410c0a48f349b5f00d4a41807e8f0b1e141d545c98b92136a6d2c645007a0862027c03504320e4cba2804f2ea5368627187c32a5936560a180869ac70504146808c9ac313a4a8a4d5b8c025f426a1c50b01d2034269ec743251934d6a94969c99770cf419d829f04f52e9e018829729ce13244374ae780ae12f252dc36d06c209a410ac33d067200e4161821493e713b471549db82ba5732494c245242d22de19e833f2c2d1de634384e32a7d07de27081512639068e1b6836103ee22dc15b8268826f04dc0d1859b0ef20cf419f802900ae00fcc5489db13e250bc11d88b729ca24a24edd8a91a92276c4f8919b1a71276e19d95ce9253350c70848b7867a0ce4322821a8ef32e546b0459b86da0dac1b0836f310d04de0d18105067a0ce419f91f9017600a402b980f1ab6389c09b8e092d4a36540169501050a605410a413783460cf419f802900ae603c71391f91ab600bc09b82852a0253046ca4137a3f2068cc078d5b005e0cf419f802900ae389c08280bb245a04dc6ca41a3807a00dc01d81a31a56356c69c980f1a7a51ac43388fd136a54e46ae41a586760cfc0be8153025d068e01e803b1ac237046d2833d28561a346d5981f048a5f8209bd501022b0cf419d828505b209ea082c36d06d60d841b7859b310e62a408289db0522045447e886725d634ba08ac115020a0bc406289f313b654e427f88bb09f257942758137265e378209bc4c905220dac396836f00ae55344ab92db059200ac04495ab10da4af496786a32c560bfc17e8735026e1de426088b70dc6136c2e98df303262d0c0d281a3024a268a45bc33b0672278c4ee8a13077e0d141058929116d1de619d83390dce1bbc4f189dd14360efc3bc4137807a04da4f9c9f3022a041417898a9018a55344ed946b10ce23f401882912c3622ec4da8e2a93e762a408289db0592485c122946b10ce23f40f78d3505d65a3c09b49db822a35824dac33d067651023bcc7790689166e4f5859a9367201c4214825a5425ada2cdcdaf0b3613a40828da108960cf4346833b05060b244f8963109f1166e2cd81051b42112c19e868d06760a0c16489f1022a35dc0a386bf9976022a2cdc1051b42112c4eb833d0d1a0cec14182f106d60d8423e81150b36028c35f8825136605946df816e93670cec19c89b51639209619d833f0272051c09e812f1ac51afe08a810505e20dac1b0847d0d1a275c6d0844b0b360cf419d828301460cfc35b86bf09b627cc0978b35028e04f4791459b86760ce441289db13c2255c35f83c909b626cc2cd812502d527ce2cd816e93e30a144eb49eb855e275e19e833b2ac9045608a82ad1bed271612895f6904b0cec19c866793b627841e589f0822b2e540828da105e20dac1b0847d2f8e296c5d3804b020a112c34984d90cf20bc41b683611bee0a14154827104c2271408a81379aba09147064115820a112cbe382f10e560db419d833900ae199c08a89d713b627844f689eb07961c1c36a89f1104a27ca08ac44b050a0d841b682f104c22714be380571a861224276833b067e027c04781371bf6373445d8083027a23f4594811515cd37ee1228d2e9a8735241228dfa974f5f1c6a18df705522e9a6fbd7c7067a0cec91680a104f5350e02597c694b72e540828da105e20dac1b0847d2f8e0cec2658a5b00962e9e6fb81051a86091401795f700ae387252dc33d06760a0c1648281050a132cbe382f106da0d842258a5b04c227145d38e0911a64b3c48188bb00ae37ea5d3c44b067a0cec14182c9048a356c46988a925460cec19e8281050a0a0c19c82eb01423574c1a947c94b70b2452d844b2b152e5619e833b2acd271619d8339172a2e9c04789c4b06b27140fa89dab06700ec16181f6af97133c2c657c780764b6ab45c02d10dd36fe19d833f2f8d0ae615c816894b700cc9e441f7867a0ce4322821c820b36846d591f92f9634bc8fc836f06c20cf419f968b00ae00a4082803d01f236946df803d06da0d8419c8267049607dc24c8a5283ef092c4d28a4d14b607dc52f831914955a2e6d8968b1ac260be2749780b03b138c902558d8c0a5632c07c33d28555f2ea608daa822b045446255b5867a0cecc1b48af805a56d409d800d115d5b86a608d60ad1747e4697553b85c61a1ca9d558da5562af29e4c33d067e4f22719c5731c6526d659c83cb165126ce19d8339136a26cc1df89b6a58b0b1496254378ada5b829ebc08f02dd4f1e9ed895ea78304ec84253b3852e54f48f5947ca667015c999539781f24cfe12580669dd33ba4773533399fe57fcb985261827e5632607c00b002255fa42fc62d27ae16a23edc85f00cd095e02b970b04ae09743ed4a278c5a1444251489d829662c23edd49b278116f6a888149305d11c60c6982c861b0c344ab431f853260720cfc06523f2067c749819f063e019479684ed2a2a40a430284f72c3a23f414c8867202e2af4afd9870833f0c7c8fc819f08e239b4276867b23f216f4c1e8e97301e))))) (q (q (q (ReplayFast.packedGroup 6 0x5b54a9588e71c024a8c9c89717807a5d4418997169b3726d46cd98a91ab9366e4da8e4b020a650cca58d9b25d6219c47e88bb272638aaca5d4c13285652601697c4b28f17a4b59594590ce55c2aecd5d9123f1874493891f0c71650e6db89b5026e1a643825941af122192c9fc6351ad534e6316836d06d60d841b78d570c6a34e4ba8c03d2ea164f628d9582b27705749204e6b9cd617c473049e586760cfc2ab855f2b42376a4efc9df077e2792a43c641290d337685d8cdd2171583e355960e84b70dc412d8484a7830dc413150cba1964f047c9487390e6418479858538f26480238fc71f0a35079601a81e4a0c33c9409f8f2297bb21043854af9b0a641822c2c433086264da2c0d8bb220515fe2c085850b0615fc57c458197ba2fbc2c08b04b17762ec7d7828b1ee116162c28afab27315b42b480d0a4e700cc5e141e584b2079282fd27332723d340a4905eb27364e4939586fb0de3f92c9cc13f02863d828eece751f02092c7b45099a1c23eac09d909896a3137c25243ad884a0eb257fcaff23ba2d4257fd93915fa19a457f59398cda19bc5a759378096029ac9ac05d021933762f485e5216d24864908cdc8c5f17ac3175933a03205147e84eaf9d5e39f40a08ee68b0b2f542c28beeb2630f44c93592f89aa176abbfc05b2efd649e40b902483cb079410c4fd39fa6649c795592d80ca3aeac2cc4d730b1416e82d9018a6a70a7c9a9592b8eb61d7442149219242337ac94c3950211649e7e98f23028a3cc2c92c80b17e147765aa866b16052cbe59791dd1a39648e02a80aab243015416e80a6b2170154053422f845e642ac8fc0b12ad161063b38d24922b610448a591d80624ab2721c55f1c865c42c8dc5f90f465c429a5c7a3269564662dd95eab22f1814562591588ce5332c89c76f24321cfc3605911806602c404c590fa4de1bdac86c2db047d642e11580289e930f247a459098f221ffac83c5210bda153abdfc03d03ce4e3c14f97bf09ae1a54c5ad3a516be1cbc3a8821ca46748cc166589b8c221f0c2d6551789ae545a100c4d70d2a53320fdc68d04fd001e100800703f55e2e3cc93eaae874fa4881989b1da14fa69f49153048a3c2a9f4c24704963b7248dc4ef123524662f7856302ea13bcba193e912320034bc55249a18a18d48544d198e2a4922657cc7d077e32d2653c5cd2959328639487230af11a9e48792a30d4d2afe27798b495672b74559853d157d14ee6578ca10a76329a597cb2f17e619a45fb4b2f8cde19b468c44b7a4e200a425b8b2ea90f5344a43551ba9a2546ac82c86711fa640e2fb84feb1171a1ca1f54f78dea1bc411a866298df1a4c6e64c65827e4e2260cc4df2cd13036abf94f6980f05448444b2d855a05a2593c7d714211bbec4595d488bf4cd46e643e585de02ba1ecc3d908be0f941ef8c6c88bf0f6460c83e3180d0f661ec83dd07aa303222dc6ef23b50df619c839306f90d6622f835908b52c6e58d83c707c20f7c5964b1b964e2c6c1f28c64964f0f3c1e68b2696db31bc63485bf16d931761f083cf18b907761dc81dcb203204c5fd57bb8b6a4b22922c3c107b60f4c6324d27af7649146938cc0b1ff18eca2158df89ce637ac7ec4e1263b02c498e47db81f21f6ac7dc0572a9a5edc06251fd805e47f2c7cc0370986014403f5887b10e63de122989b84a23ff2c43ceeb048e3b2abddc7dd31355ba64099886a8ab138ca2a41a3807a068a594c38b16515ab60ca8064a6730bac99c42d5853e0b52aafc4892dd143c6157955e99d317fc8784935926a33a20fbc0bd03ed2c7639e8b1c8f0b109c3c2554789ce551aab4d8a92ad156c638095b0acf7061cbdd54998d265ab2074c0e92931379e0828de68b3b1674b3d417b810605ea4a8c84b12a157ae27995eaa99b1364a6658f58f22136aa07c219281e0872c79c5fb2ae963c647e9572b1df1d3428d578989125e22c76c2eb031a37da933c04b28ba02dc93354618d1a079c01a804b0c8a502c9f38029287a5182c75c28910dd63a612388bb0c6a6184bcf58e7816221d2c72c7010f865c34a2a58e390ce23f4af258e183ce3692a1dcc4300ae50eac6fc2b10d1a026426d802127b60a02c6ec2511cb5230e33d88c328f9636e3948648a4f31bc493c8e2eaaf319ecabc58d98e521c5c28d58d7a5a21a4c175802509b602b49ed93028d631ac4a5356ad85425ab206cc2a701b163562a28aa4b1a7053460958d182863f3ac67c64f0cf613c436c50fd8dd210fc4004f8da1fa3e32c5dc289052244a2c58c54b1549628e6939244b1374914c4d8d279026349ac4dc80b197d349e40c8d26b10f202c4088cb4b0c74a6caab584f8dd608d43125841a5fe543ac1ec2ad257560deb5084c300a2536ca7753e992b64fa4b4a55f3816257caa2ac7c328a948862f28559244160d690598a2a8df0544a37581f8c5a560a9d7c0bb05c64ebaa85c6052a161c32be8c6f90de61fd4385576581760192bb0c16f26cd5ade1628bc2ad4b5414aab568f80966112b18c051097a5aa403e56178d1a583e34a8648a60f05fc98355cd805a219c6ca55ab831a176aac5cbbd108d4e8e30793a2aacf5694714ce291b9955962ff94fb11fa243c9519768aa8f0b14a94c7c52a5953beb5093cf2cd1520e2e89764a7535344a1f4e2782862af270ec4ed2ae525a64b487ac9c23) (ReplayFast.packedGroup 6 0x607e0a58f2aa72b52ec9ca580f89be127abd8c62700515e9e3009854ac6f112c0a39636aef30f2c584577786ee098abaec5fd2f4e4f52ba8c55f028a0a54bd8858a92871a4c981986d1c8a250ab91c2c10d855c5e97d946aadc334346878819196159163089644943f0abcb674a1d8ece287c50e880f13dd4aae955946aa7931374b3485170a325a8402884c3006e15ac25c93c929b61cbab46c6e5108d5a1e148886eacf34864b3f8cf0ace74aacade565188e64e8ab18c68d055e58e2adad29b0b5556ce28b95a1a5365c8a25cc7610ebe12e268bd69f2d9d3456aa8906a996f345468b8819196d550637e9540aad3196cbbc46bba536145c99a95568d5b1ab435d84daaa5b1f14157952c9bdf0a5c018808910d24a9431a824b1bdd557ea68988a9c470aa40f38e2325c9347e253864f27c6347aaa4c28510dd53f626786a0a9f307ac172966aa9970ac434682eb2cd609fc01280af27b639923a5c2b109ce1a34364803928da573c0f392e507f61d2aa3fc0b313b550d61b8836304d1508e2e9947ea7e702ecbcb817d0046029a269c55909e6134a9d7c5672ca14e6e2f2855929f94d76017975ca6a31384c1b533b8cf6539a984c0372c6148f61459004856b0ad49d3522585d663ea8f2d33b0d8d39ae05b95689ccb1a3427384da9cbf043cac1434d807a4e941a64e538a16130255fc291157e3fb2725c6970766036271ec64f141538c629584c0957f2afc142828d1fc238ae3218e1e8e9708741c9874b06a5388e9f9821c8a0b1414a1f4e1f8d1a137cae781e70c8a00f4aa44df39b82064a6f7d1e91bbf003c4b94dd786e2064c4af4d9b8a2e63fa6bbcc1d1ca62f3202dc05b0cba12f26b5c3d70b1d355e15499109aab18b491e4d518e923526282851a9a7313a429085eb0b8534ce27382b13221336e2fb92ac817f02fc15c4c978b4216642d3888a990b1a1c37e96f098e700c4a119478857348b415c92408b3b14642ce4c4b8abe050c2fb8081091213dc47e8867121e2314045869d2e21306e12590b0957f0a247ee49f9af9e1cba4f9c6870c2a186c4f2c6fb26b9236e03385450ce9168e2d1968c9173208c3c44853873a4a323a2c799024e10ba395d77714bd0d6e2b885d681ff0e2c45c88b310a6236c1ad80fe8e371d14a1a40ef81de27e237bd909250a1b1a367c0b524491176a3684e50c8a502ca8285a72d0d0cfe288981e865f148426784c90bd60c4c48e85c10d9e567c195d4ed09590c4e480959e84cf17b4c5e41a38cf62afa086cdab23f204346d596e1010a0db41b5836106de068c09b86991aae00b418c82671ffa0c4c16c8105017604549ff832b1cc211ec2758e6b2559068eb708085067a0cec6a6802d301e56d416c827b0b36392c1428089183659e4432939b0346376a194c33b067e15ccad041a3867a0cec16c939305064ffc70f86792abe38da086cdab022a1cac393836d06d60d8419781a305c6043405d8c4f29ba553400e86630de61bdc26b880308f64ebc1948267041a4d42086c2e3020a043470f845d2a990436171872b06da129c33189e506de0d84086872d0a6a1c6c3b996e108ba02b44f98b9b898a2a7a4f9c171022a1bcc26c86790dee02041b5836f06760cfc2f096730b9e20c40c9832b026a08ec09c87db1bde2afc6f949e5820a35320d1cdab13ca068a182ca15313a281a0d1c1050e425b8404281150e360db41b08e4b00ca306c70f859b116e2b9c0d1849904ce0c124f2cdab301e36ac05d8b9b065e5b846d580bb0102166c4f28c851896325c639814313e6336c69993091a9134ce33d8081091224e4a7c94fd007e1794a848d5499b738ac49c8d5c93e713a44f94c97a73a36aa625c5570abe312c6394c859c463544a988e5e98e734cc6eb95311bbd312e19d833f304527967188c4b13ca156471b4c4b9a9a387cc5b8e4a865f36ac1b6836106de0cbc22e8c4b116e56cc01e81051bce04341338e011a9a03e412589a498970d84396836f0a6a131496581051bce0434a658d4c88bb0d8408a836f017604146f3810d1a9a03e422e88b70a731314552445d9a9a04541b68361007a099c700824b14bd0cbe19780bb020a36da197c32f022a13144fd432f86de015c62191e486330b6465d43058ee62cba08ac305022a26d4382430593e20c12189cd91052e399208ac115060b650c182833d2856166a184c60d030a4ca2182d94306120c64182954d062638f4ba88e1e86271a644da87031012650c1848319060a553418983170e4247e46cd810527fe5c5c6b5993f1aee193c396836f0a7204140ca832f06760ce466d8c971796333c6258c73190a0acc3ac845d077e14a480e4cdb8d321c6c39586491a7235dc3278cda9ad70db41b5836106de35aac9fd94323f20c2418c83052a9a13126bbd94d1aed34e669c961d327e3642b8bc72b0e360ad4270803b0c924d42b3cc0b52cf10c266cd9943274e0c24b3cc0bb1837067c6f34309b2864e9c8fc8d9b06da0dac1b0836f0612306c6b5cd572c3a364260dc9b5061204145cd9943274e47e46cd8c1b1a5635dcb6a952b11ce35ac95196792e2d306e4da8721328647e46cd994b18366536b0e8d48b297650c8fc84c497370dbc02b95b323c90c26ca189b50e421c6c1b08e3d2ea2387c45b954d15ce00f418484991c021dcc5cd5751b28647e46a68d9b0cf6)) (q (ReplayFast.packedGroup 6 0x1eba240c435073a20ac2404b61a386461c32791c896bb0d9c7554b5780ea0c6c1344b559fe23fcc2258fdc969f433c80c4b4582ae4b12591c39907fa08349e0483b86d20dd423e431790760c5a590d14b2276193c8a74b1f83a247d220dc41b27720eaa584d61302d12c0e1b3837704d11dfe29a80ed0bb50eae3bf841b078a0eaa22bc41b078a115a57fcf5d0f563d5a4b4c68d12d12bf60b0964495e70aecb1e4aef8c164eba22ed83308b9096e1b2825a95db014425d4aeb85ca648a574c3db18b92b9622198a295c713bcbf34ad5858238aa569c2ab1c3d2b361e7925c906f1cfc41b474587da1d1255cc50928452ade01088f686734c6ca30404f8672013a54bc5692d952a4e26b94cc9523138cc72456180623c0a0cfc195033d0eb6279856087071224bc34255870609520a7c14f07592a361568e44862f0c5c2414a87815606f40574a8586ca48da540c2af0d9129fe175827c94e71d441ab4a4982e24b52521c23b01e201e2520c5490a962fb251dc4df290d28e61b3929e946f00dc26a856f256a63bc24f4a33961261ac5864a2f8ada6072511c5670a32145c9ca494385b6250a510c15302fa43c24b4c3b1055e55824b3c15302fe4d9a3fdc5ef12351c3e3fd870f1263051c0a58f30846b08d491a86f0924f1d7c3ad9868906f20dc42948cf88820f92466cccd246a333a459c2d927e522b6951890f0bfa1e8cc0093c489e313c48f0489788620c2c0e6934c90430afc95d481f83ce0a9cb1647fbae063c923cac78f0fb11cee5d885490a9a309239cd0b90bee42da387c70f30be607c7c4470fae063d5a35cc04d2ea5194e2b995aa8ba3130c3314345886610c405642558e7207c41a2889704a9160e1ff927a8a8703b4c3a442383864d321fec399061e11f21afc9672522595a1a4c8cf12d10cce1c883fd08f90c7651086c284ab0bcc12a41f583a6210466941358a862d12049d0431e623a5c8058e472051009e0fa8093026a009c23584350eba04540cb420b8bce179484b4197a91602ba0a7d65b068d04d604982ad064220bc0138093032e1ba49924027886a20bc190809307d6100c0de848506ce04d401388030baa1b8441783210d721c2a013c6e90f261fec0134135886a20bc0a78800804f064c09a80272605053e3c88793064220bc0a741f5812620bc19086e9032f0abc3834179870a0d1a089c39d1a79024e190882f02261e4c3c8929d19a606f43ca814f0f261ba4049931e829f136c35c870682270c8421a882f30da0c7494e8cd3039a06f43ca847f06fe074c0ca92a70886200c87e88010b6a4d9c372809302f22a4c519862d0d6648bc86681970416342c63f8b55171e34842c181f50e72044c0a7420b84160ccc1e883cb16450cce81290210f46205c83f8b8702262d1a105cb571722316c6448ad483eb0f241e58b56832f2fa45d58bf91472288a0bcc321086a20bcc36831d253a334c0e681bd0f2a43f44008093100611fc1bf81d3254e05e40cb86b30e15065e366819706662dac5bd8b79041607d449388b32bbd0cce11287570d9a0ccc6478c63152e3104105833101a60d22199c33318be153453f4333844a1d5c36683310666034c2a68c87187e082c1a4c429117d0cce11287570d9a2a44539820b08521b8449585d1118e036c5464197949e2ecc2a68bb682f30c8421a882f30da0c7494e8cd3039a06f43ca90fd1002024c37286cd10064d9c2da847f06fe074c0ca92a70eba1f7408a84430846065c19986b302f21b84a34985282f3200c3ca90fd1002024c35b90cd032a1b3421193670d661adc11286e50d9a16d437082b11fa6174457f83490ca605e2199c321066505e60bc8a84866720bc3854179884a0ccc3ab80d306be20840bc8113163e150c5904653884a0ccc3ab873b01a6231c1af887112562084466865302f21c3c08983ab07962d2c5ae854116891cee21283330eae1cec06d88c706be21c44958821119a194c0bc870f02260eac1e58a368e772adc55c8a2f0e9a4a045554349844a1d5c105892b2bb6034c06d83491501024e04986b9044d0d261058927116607d439d8348832f10941998757032e207c4568b03174a298411480d323e63d22456c6692b260f240899080832f2bcc5268baf032e2e8240fc285147240948028303115a28ec4988b0317da207c089858330a928ee5118afb14b22e8c0cbc229032d28e61e483cb160a48bc57e4a23850a40948028817060622a495186a920421adc3598bf48847108c5b18b610a9a28e2211ca23147629045b48b8d15da108c91783c91726290cb2b4a418e6629045748b8516ce0f24917842317160d1c521d65d116129065208aeb245e2bbc572992694830f2481288170a9a29049178a4894772dcc5b78b7115c648bcc988b749447082c49388b3144628ec5b9854d16dd288e39d81f5068a0f245114a3390021b9440193670b6a43f45498a33171e290c2a68b86946728cc5f4959117f128ce5438a331a362b3462b8c89169d28ce2128333146631645aa8ad304460f240898f4901a637548f94a33987a2b0c51983c9204a180c80c4c3d987a15345a34c3d832e088c2a68c50950f30f463f8b23150e3226111819695272a4c648854d19111e563ca926f1c8a43f497e8023015d61b61c883fd08fd615639c83e3029d08d637882350de9608e26f86450d89) (q (ReplayFast.packedGroup 6 0x3f1cbaa8f5d09ba4e34511860b0ede271c7b387671a3d11264ce8f531eca3d5416598e91ec10b2e4ce8f6305961a1c4ce87af1ce2137c01b8d69020a1124466c2af0e234f9c1d9c2af2a5a1a1c90282eb2d3208fcb3583b303da189c39786f90ade2ec2224c99d0f5e39c416584df088b1a1c025920505d64b549ed93030c4e1bcc37c86fb08820c162ea8bb085970b2c56a82cb133a3d547b287af1ce23d8432784df006e3d4c123868d055e53e4332844504c647dc1b383a1060a128424f8aa319c218b494a854511990c1603a8305142a26b494a854b140111167b08f650c9e137c5fb89cb17961c2403987c514ba1b2431684952f3e2f5c496853f30ed0b2e4ce87af1ce20b2c19cc2ab06710b2e4ce8f570f5e39c47b08f651eaa3d4c91b9539048e13a43278d651ace23f448188fb111e4b3c42888e506060bf433a867324225144a33844508920b2416587650c62003c00080470a3e3d7c4638df703f252943888171031a0f547ae868324963f1a924c299200943a667490e898bb1ebc62e523785260a1c7aa51f58dfe60c28f0d551215941de45d86352f252256aa88eb6899b01d497240198032133444a81fc9583392c9d2468595821a125a0cc1d011e2d027a4d78b05012676a60899d09c23d247f0cd1b2459321e31a8247190d26767f18fe11e9200ec83b8489133a025c83f8fc71fde3fa404185630bd630324cec4891fc23d2491682ad248204e4142907723ea267485c90050f565dbc49d89412eaa482c7e3968f19ba5a2485d499da0ee3d2491682ad05523f848fa8aeb248204e4142869923c25a3c7f387050cca2674bb987ab127e250448b920b246e48f62ac85e50b1548de87590af0c9e48be12393d2933b492480e90c528fa1564327893b133a5e228fad2410272439c86387ab23c25a3c87791f38ab21794c1a858aa3c305a492050fd8c6a30f2867c64f048e2fda866c2c9268141fe27299110ace352c9a050779e9200ec47b8fec9fc31ebc7454f498f5e02c47454f038f8a1b223a5c03924ae573c0f3874b0142399401487990a1a18f270fd38d09ba128424f863f192e1674ad94d218c96483a68dc2ad31ad1ebe7f184e91a4200bc3d794f51a363d8414b886e98c71d7cc0347af9a423f8c70f87af1ec63aac87947af9c3e34843d78fe318c63c0c7a48f69aa76189ca154f499d5643d2781cf611eca51e4a9d88590c965f0a755c24b2be938ae55e8f249c3f3fb43d78dd5857a4e9a69ecc631fdd34863d78fe31fba3484aa880451a793486aa88d209a7b54bc7f74d2180ca43d268dd4c10f5d33b6a4d8196999f15a428b8dc68f5f3f7c7f196811fc633b479287af1fc6333c68d8fdd2c4a011402e88bb2a5e23f49518fed218a5d8ca6a4d1b9fba46647f74ccd889a0c0a3d7cfe3199e1ebc7ef8fed117623f443389791e491ebe7f18ccd1fbe3f8c6678d1b09c2122445d88fd11f64a8c7f687af1fce3fbcbaa97731a17342c7e347af891242b485997552ee61eba68dd1991fb91ebe3d790a89a1738247f04ced805a2afca804cd3957e538a667cfe3199a0174c648fdc999b00bcafb82451fbd3246ac1851109ce4aec3648139318d2e4e26f93fb2a820b8ca9d92052abe1e3491a94bf06ee0d941b885751725323ea79959c991305349794c878d52001c1eb830298ff19143a54c6380ca3f8a62ed1f9325a3b1a62dc15307625c1a62cc2eb25aa1a4c4bb80252f99086610c821703d21d4439743378d1a0a0a19ac0b7326d006e19a83370035102e205965298af08c491a4c51a7a24ad2468c74d11a13106156922c987f02ccc9d4c3d8f565d425fcc61514192fd6227813d16612ede8bb85e322f10e4e21d877924dd083e1c9820f06a108de28b85aa846708cc11b80289047208c92c4bb19c5e63d44014a2389ba288a5d7c635311222ea5d5c4e919d92dce5b98e9a974b091c7464ba1b20a51aa5c9c193032d2e4678e82471dad28de2b38a36971b2e3409d9076971b4ac47e345d18ba20a848044b79ad1a21322a9c4e90476567c29085eb11f623fc472890712b612b401f866d00f203c42a945d18ba22e345b982af054e0a841428b791dc6441c8b2804b00622dec9689143016e13a4c4b90bc96f30a842e88b79054e2e9c7f845d1971a2de415682af054e0a841428f8323ba3da47c28f7b0c6a17447bc84e900964b4496a80b702e213e47aa803711fa23ec951887712161a8c2678b912d2a3dfa5c8c69305d64b54c7697d102e23d043138b8fa60a00a22e8c0512efe569c25d85d109812e365bc82ad055e0a9c1508285171a3e0c7b48f7b0c6a218a5c6c2af05422de41538285171a441cc47914c971b19eca738ff097172e2c33d94e7312644025c5d107233645325c3c42b24652e1602b954d0592600c2604b79855a0a847c082a71ffa00c45b98ee1050a452c044886711fa2de45bdc4c319fd2dd61d881532da20a0a5b9c2ad00ba0a8415398f723ba2dcc142914b25d6219c47e8b752a72458a5bac2ad00ba0a8415398f723ba2dcc8a5828525d6219c47e8b7516f322ec8a04b75855a0a841538b73050a0174c7b91dd22964bac43388fd16ea567c5b84b7580ba48925b9c2a1054e63dc1258ff096e363dc8ad8b6f84a2092c8824b6b88e621325b4c36924c52d9e14a923c96c7051c14c808a8f5f02747e3435f86be) (ReplayFast.packedGroup 6 0x19dc18182fd0eae19441988733070e0d1c20e88b1117a011c29284ae81e713a4a7d890526c223fc95288fb11ca240c96788fd10ee17fc34c81370912149c3bd82512a622714aae969d00ce00143ac865101ee03cc69d8429222237e4832955f291e4072214c5ff089657c41808429246134eeb558dca8ef73b2c69d8ea52e7a0b4c76986792751149e27494fb11f6242c4818851259e23f448785ff0c5a1a6409b8489048e2974b0a979f0ce635147768d471a823aa4326955f0abe5cbc80e858b0e6e2244293877aa4f7091cb0a5263acc25672456d2a327aa4f2c456525d8f5660046bf52598ae2136a7ead2a1265d31161798c44856b31a415a91991e693b86b9d8f2a9ab71a4cae149939ab6227619f889c925f1b0c3de944c856b31a408b8ee1056a264c2ff8fd51e72575447d892f1f69420601a81e70d73207cab186b919593f566348ee1056a3f547df80651f7a0ce47404fd5822e264c6348ee1056a0114b6288fb11ca256c799499398d23b847d682b589d2122408b90430bfe42044c990512e52575447d892f056a13848069565203a0afc70499111d61264e15a869909d2122402e92590cf65ca47ea939b0e0a13144c94fd5856a13848069565203a38247ea5259ad8a23ec47296712099420627092592102355c78d525980ba63248274ee198d23b8479a5257876238ca3f5d2e725661faa91bc573318548060a596109dc3138477051d5a3f23c3a770d1d5022e48dc7708d571e153b8636784e924023b84ab284e909123c7477597291c123aca91bc4e90912017445d88fd121e4a8c82185ff29aa18b46ad9051203e5ca47048fd69ab71eaca7e8d5aa40302c498e94c91611475627481170c0a138415a91d52102470c78d916129f6290e98e99111206241409c8285259e4d8452151d5822e0ad402e80f9098a392438295bea10348ec72480b10989171e0b887dd0b8d3f8e3bc8e8298d3006c79a49698ada25a262ec68d055e61324b4c15b12d1006e00d8c6918ba336e27280b11a3664423fec6870ff931de2f984fb26e25cf2634c01b19b6414408b8ffd18d21814aea88fd254631da727c28517862d9a63bcc7700ca403a63bc69909ca0bc4145947d0c5a560c38280b1263a16845064c69822e41447fe935d020a31a40328e8e98d31814aea8903259e23f4951828b28fa18b4ac185190c0a00ec698962914463a441ab8e992a6e112cb8c977b0a423a84b668c6918ee210463c4cdb99b6413a551caa3202a113c8024d6789ca54fa1fec58507f925fe30485f323a91a0e14a87ab02961a9a00dc68300363cd2497c559181e5ea2340c03f1245156e09f93b0870717fc27f890526c223ec4728903259e23f427486808037138449781170ab6006c2748ffd1ace0e0ca5a809d200a2d9c5b9438389c217fc27482f12aca13ec47e809d01625324c6b901d0e0a45d42ac897f0705359e2708d6709d21224a5a907b0162012cb9492d122c5359e27084e92aca359c15699109acf13a424490810162635cb94917496e71eac2ff94fb11fa243c95193aa948700cc058804b26824c4c164817105fa290c0d4492f8ab6006c27481171ffa63f409c91f922c21384c88804b016217fc01994fb1206241496793612e9e15762259615148606ba2adc01b0066045c05891f90096454c91692d1055a1c148b8844b13da16149a683fd00f1134630286ee8037393c7fe8e9b022e122402296c514ba00bc47e88fb11fe4a8c47292a52d3a018c7f1801b16e653046b3401b89c2243c2ff8b7324020a543d5814b1ab61a9c268855d0ab618dc00d892e96e72dcc91680b5201d48068ba98d7016a40127f1d4c122c1393e7fe811726ba3c2a6b4c2952ee1359e5b39771200935961718c629ab71eac9884d378eae1d642564ce1807e2922669c09d1fe525860328f1e90af1e3453242bd89ce0af405a943a8f5b05c4ba4468399b63cd2340c90f091204fc2af972f05a6162c28985150d021a0c6698857033625843d684531ab606ac07a80fb0a7e05ccc244cdb9a663172669c44b2c4e06bc368976698bb045c7fe935d1d352f5e0a597a69797139c16299109547112c7274a65ab1e480426d4a5dad8a53cc8fe477b921e04fc2af82d30ef6162a169c08329bd045e7f1811723f20b4a4e5d4810bbd267615998268f5f0a946d0444989d2336a169c7af1d86267473881170892554475b8ba71d8a00c469b84e9020a2e4c14282d3255a1de44e54a018bd64ab24e5c5eb1d81112662e811685a713a475b8a011d7d0b2e31f82d2822f3f7c1658117133a2afc4e594e300021124bd48c6f1fd128062fb991c93972afca7189ad80623f72224cabf09d25054b9d870e85a74a6c98f42cb9fbe045c7f78feb2a5e0004669411788921ebc4ce8e7100960b2c169811709ba1a4c0f382eb25aa4c7c98195ef27b5045e165899d0f5e39c422488bb11fa21dc169804b006e1a4c0f382eb25aa4c0c01495ef02e20e9c063812914ca045c7e342d38d9a3d547a9828b1ec218d412388bb20ee2ebc47e89030ca24a8c44792cf10a2001c64382fd060619dc1c3841d1032042e22c810b05a524b6511952088931124165899d1eca19ec34c8d690f5e39c42748489020a3d84382864f117654bc47e890311f6002c1c1894911ca155cc6786d728a20b243ee851d0b763d7c6fb85d7031a)))) (q (q (ReplayFast.packedGroup 6 0xec058804b263a04e40ab932d15d6408438286652d2215748b2442981ee04f46a0801b09d2129c48d811729f6240c47f92cf254a51e474e8e8f00762d1412396151d2103de09e803b01ee02d4a638ffe81ef13a4253801b1a8204f49a3811729f623f448785ff0076138407b932d299202c4c88931d027210a42538615141a1acc252851131b24fbc32f8e3d226110a63828bf881ef03dc7469531200103de74686cd09d2129c00d9347022e53ec482936111fe4a9447d88e512064b3c47e890f0bfe04dc270955d2d3a3ffc6d18da71b523fc43678ba50ca24814343852900ce15d42bb80f7297e10a464882c51fe504f66a0801b094e4d1c08b8cd30a4a530409e4cd3894e006c9a38117117623f495185ff121e264c669801a9a830214253891b056934c69518d6892374d1c00d46cfa0023ffca3d8ffa85731494809413d813a346a00dc0bf09ca006c367813c8037006c48d82b929ea3f2248dc13d003602fc27294b51d110ae609e80bf09ca0214253924318d104f609e8fcb0037530448d82b9027a006c8cc8c77a026305ea98900e8037065404284a7003653d47f8491ba9820ae409e80bf09ca3a3c98e8163200a181448d907f2019160e0378afc857302fc25382e9022d04f6274813d09f2240c96784a70572045c05f84e50b06305c2928fc92c4a3f34bbd82511aae3a2260bcfd70b0713a409e84f912064b3c47e92a3094e0ae408b80bf09ca160c2928c171aae589408284a7022e13a463b8cdb9d2254c48cc902298ef5354316977b18ee0a3c1288e9928fa34c46a08e9e982f139460b8cdb1fe634ee0b1931c8a4b13a427c88fb11ca240c42892cf11fa223c145852499b7305c86688d2982f00ecb148ba52ef63a44b408ff2974b09445d24583894e02146349625203e129c08b808518d24e3434c82f109ca112cbbd828f04764224154919920b21c142c18c168ef70944bbd413d894e0ae417880bf027a017466d845d209e0944a6a862d0ef60bc422e919920a5336e253813d0572021400d84a731ba045a09ec2b905e202fc09e8cdb08ba3f6209ec2b9094e045c17880bf19b6589422e9021089604f469d4d41898a559a69dce9d0c0a4cbc4829361035605c4989445dac4a00ec272946d28161914161845d0b42169c9f0875b0eba20ec3618687108e1c2266dc2b905e202fc69d84a7010a006c74e80b119b62bac82987050cca5a4269dc2b9094e021400d80bf00765adc25382f10d1a34cc15894f9299650f474682651a763a4491a82470c9e0a1c5ce4b098d0e49d490242b985d202fe0798d4105722c2405f900a961302142538d41056a37e445d88fb11ca240c42892cf11fa223c15c811709c203cc58499111ff20a1429251fd8d8a3f6e36487c50e1137e615c8d4101e637e482242b99a8203cc7ed82b92015406e8cc8e972a62411a7edc085094e350415a80f3022e637474b4d4181e63f6c6a080bd245a0aa47fc4d419a823f6c27080f309d2406ca5a900aa03721e40ae901b017a48b414284f911fa240c951888f259e321c82151fb82e2400e2ab8d389a833f6c05e803b01e635027edd3bf01e6402c74b9681068e3fe215cc0b5057103cea6080f297ef01d45fb4b0989c263f40588b089d5305744104d1ba00a2d9c8014b2d8bfe045a52ec15d25891d3e3a7958281e72974c7380f290eb02f443a4a5d94ba03cc5968e892a6246647ed4b2d917623f443b890f01e613a424484a705a619e42708b2d022e17fcb97813f0a22560c15493552112132c9168169074e0fcc9f890590142031c1084b2d917623f424484e905a619e4270908902ba149a52ec0f3010a129c15a8347816621d2079c085094e346c08b8105056a03cc27098fd165a6442079c4e929f623fc95280f31fe251e474740f381e63f2452e8e8881e713a4a7d88ff254a240c96788fd10ee243c2ff84890abe04fc169972f0b161444ac1862d01e60d1c7468fff138a094434e800500ce0c0c0ce95c8868f13a4a7d88fb11ca240c42892cf11fa223c52e834705163a72079c4e929f6240c42888fd121e17fcb9785112b0618b48fd813f1d5203ca8fdd531174a5e7a754c4e929f623f448785ff2e5e1444ac18641027e138447f92a510ee3aa46d48e8d20022714aaf8005291e47f2754c4a714ba34c41d98e9e9a374a4475480bd1a361384c9d945f201a625494f4d1b9d5202f445d8903259e346c7e4922d048e0a1486682fc9a3722ec48192cf11fa223c95180bd09d2122425382d3282e1384916993b1a361b3433d864f0e0a3ffc509824704d6273268dc2852462346c8008c8720453aa69408ea90076138405980991a364a748298e9d23f63ffa948d291282e12248278fd7017a5eac270922d1a364142948d291201d4a7ec6b9012a5234a4494ec489253a5a047e484e12f5602cc61f98d720014a7674484e12f5602cc61f98d71d3d4a469408fff2d023a72940c03b016623da8fece9923fa3fea918d05323cb13840598c3f31ad400e3d590769fab5f447fd4ea99fe253d47474df9806602c427396972701372e8fc8f0a9a8f47e47464d45a3ea400a6a0c8f720891d6612396290eb2408255bc2b10d1a2adc8f24d3ba9963a7a3bdd5332da91d667ea96148eaf17fc4c945278552079c7a484da8a4b18d41a3438785160a1c810434789d2091cae58673000e) (q (ReplayFast.packedGroup 6 0x54e4a978b8b312a23f40008f8d220a219c043945f07525fb408b41f383aa40044fa88bb11fa219c0ea84e92a5e62540009687010e04dc76a91291c1644bc09c8567144613742d88467294e31c20eac9f51d56109425384e913ea00c40f99527022e15ec5d385f7089213dc14288fd10ce021c6ca8f9d027247e405d84c51d1227dc71a817d0c266484380847b29fe55ac0ea4425894e13a401881f32a4e045c5a2842528b63a3a212c03109d22d142539527022e369c80941f393ea10940f985530d0a2e9c09b84a70f6e0a1407591f91aa62e4a3dbc031094e35fc7e081168d0b4754a97803f312a47e4bb28f092a1201922a9c1f309d22d1480541f3884a137c4fa8ba7026e00c4253855303e61a1c37e8a1d022e35fc30282850d0a3684aa093fb0ece644c3a387b70c7634345328618943b07cc01894e3050a03aa0f9c1f300ca47e474f4787a5964a546fd41f389d200c445d886f11fa0a4c433808702720a1454888bb120621443c3876703e6193c54b87cf2d8e11bcaf6970f072e02ec50e4a97a3f23bb23c3d0252d8e47e479098951e31154e21289f50f0e154c2748b45094e045c3bc868709be2e9c09b8031117621bc47e82850526219c6d09005010e18643e7984d2dc604e409d8a970c8218ec6e995a08aa72e9c09b84e9168a00c445d886f120623fc142829310a2241c8028687309a190431681612d8e1f3c6d0901509be129c3b386771c36641c2a985111a7e3f3270dce1b0765154e01b80b70aa51e1e3c3842492c317ac2908a048f0f137c4fa8ba7026e13a45a28031094e22ec43788fd050a0a4c4339005010e1f3c09c89610e1253643c381170276404cc4a896920f1258662e86412c2e58e23c3c1390f9e51546d68d16884b109427489f500622e9c45d886f11fa0a4c4339021010e1e1c5d384a72046045ca4c987e8f0f27d45d3878723f225823c3d1f930263c7cc4a8f14884b13a44fa8b45174e455477189f5174e13a45a2842522ca22ec47d890b0d2637348ae974923f6555a212c9f5174e13a45a28031094e54e45c5989511fa3e348ae88670752517c043842520f91a1614282932199109609d8116823b22ec47e887710ce13a424481430abe0b4c6ca8001000a2eacabb811d0c9a1e1c212868490af0b6cc868857321d43363438da12de24092811c4a7128702ec4a1501fa93240827e6cd170b61250e4b68c4f2ab20bb40be8025128531a605d9506980f159c05d94dd27fe0c24a1f82df30f927d67e684a713ea31a4c098c06a03715ac26d4fcd93ea006c79988e91f993f5e3098a0c9f9b301c4fa801b23f23a02775c8652c5d312e2748ff91fe6312cbfd8fc893eb27d47fe4e5d8532406a6d1c13909ba129c14c80bb1f9a159c30692cb29a64a542d549f5980e00c44fa8eeb1b460a1414b84e92a4e0654178810d094e39748e196ad172647126d1c9f51b463bae8cd8293052e129c08b8031180e3bac8fc8fd72037604c7e6cfcd20393f5ec098f129dd7372c8fc959d11fa219c6ca88e91fae3baa6e5cdcb22e23f3605d8fcc9faf3c6cc5c8e889f9b11bcc0a97fe9f8302eca1582d921a127d625389f5022e301cc1791f91d353e768fc8e9c93eb3e7460389f511d2529482449f593ea47e4a528f1293eb129c2f597a90a4200fc8fc84c5017627d44fb82d9194e029a7ced19b052e413a71ec01b1e6d37e63ee94d69b535fac9bd4da7992200c4a9c886f11fa0a4c43390051b2a4034bfd8fca9b4700c46bf4c07980e403a6bfc4e9312d35a6bfd90048f631ec44224c07980e350220dc3c50835355e3d597cb25c124de29085eb140a3f0438487e1141224dc50d4a058c221f0c50295370a6215a42d44d4180363cd266dc5211411334e00d8f3899230cbc6484c7598ea39fa648c4e90bee13dc47d84892efa5ea263ad2a305a635fc73797fb1ced305ea2f81168e23137c38846cf91d21b3a603d2a91ff92d86148962f1ff12d1601898ea9683006c79445c7a6f6171c96a49e590ca242c491491b89d21d5e01696868d9f1a4c6e691048abb006c79345298d0e279215cc4e905470a44a0a40bf9cda006e05f82b900761394151801a857302fc00d95f30a520ae48098c171d1d10a62628e1e857302fc00d815909ca422405f82e9003657cc0ac92bb248200ec04284a718d2535421496b70c820d5c15c44298a52129c04280bf05d231a400d95f329aa056495d82850e0a10a4acc855c8853129c05f801b2be614a404282e918d25354316815925760a1445d88fd254651f4214855d898a35da294c0bf003615b47ce442984a22e4215cc28500765adca6a84c50d661af46bb8b4118ea3394128824707c63b2a07bc4e7322103ce37184da817f0ae407b8085094e02fc15a80f3203502fe9a380be81e703cc15cd8e701ed03ce15c84e101ee35040798e0923324fd474e953120a50ae607b98e7094e021415c82b5117623f4487811725461d5c27080f701e6382466d42b981ee138460380f2827b0a3c76540f7a982129c07b8429027a34cc058932d15d62d8438298a0827b138400d813d1a8210a4c888285094e4d1c08b88bb0c6a23f499692a328fa0ae2214c0f71d2e006c07b84a7268e045cba18e5a827b3fe407bd4c101ee04f46a084e1003613a4253842928de045ca7d8903120a4b3c9b08d33094e1384a3781170bfe) (ReplayFast.packedGroup 6 0x42c343943f0aae1eb4024410b93ea1a6409b802b0036129c0858f7d1ae23e143279895006e3dfc2b3943f0d12541432f8dfb202a1c24b3c9880821727d430284ff12062144967802b0036091cb0a84df021607cc7d88f890c9e5e7c33a862d0ece1a341578f031f6507ce0f994a51f7107ce123979f0c5a529462e901c821727d430284ff12064b3c123961511f6242c015801b312a2b8c7d88f8f12d23d42023c0470d0e1a6409b802b0036012ca2f80b7261e37041768171006e50fc2ab80491f56363c2b5856928ba47bca5f807918e20e6464b859d03bd01262f58d39252613fa023c02b0036517c05b80371e66137c01589f50036129c2f58521312a3ec45028fc50e1259e49b640078752001c02389f50c6a22ec47e82f1009209242fb88770056006c25391f905b61a4c4a181170d0639dc150949904fe4ce473783a702e2156a023c04713ea22ec48188510c6a07cc003802b0036042c73a802b003627d445d88fd008e042c68d8877094e0b3401b86930096516c1c0410b8c6a22ec47e92a312064b3c44784e9048e0a2c292975d190e2ebc17e83030ca2107408542cd808e27d431a88bb12062144967802b003613a425387051f0a091c14585252eba19dc83b8303022e3f143b1879d0886106ca2f80b7108a50144f140499176240c4a488fd254613a4327867b2a5e0754c0495fd319e1b5c024879f08561fa491182cc87035d24175811702e20e047bf98ed2fa23d04212c6270abe2e3a1c0c5ff0d2622ec47d890b09d2129c2ac99470b8a14743ee86f90c96189c5d785d104f9011e01589f5003663a46b68d6f008d001e1c080068753006c0158f36870300ac00d98be849300ac00d91f91d0907ce12487690ced075645d88fb11ca240c4a484e90c9e19eca9794510dae16ec6074007805627d400d84a7000e39d47c18f7d1ada35bc45d84dd11f6242c0238f850d2637340f98f7e808f18d445d890310a22524274864f0cf654bcbcf98cf0dae01240238249170d001e01589f50036001c7d7802b13ea006c0038e83094e075426e86931b9a3edc2f584ff11f6242c0f9d45b2e924c7c08b81710aae5a520eac9f5048e00ac00d84a70e0a075409b8e831b2e3f0c32784dd006e62547db85671446119c24f865f17ee5a420eac9f5000f091c45d8635051641dc47e89032546223c9678851190e1a8c00383030cee19fc39983810ece0d7a015c9f500565394142802d138a54c40ea84a703e6358408b9001075223a421294dd1fe11096075910487530754015893903e6129c6b08117029a15ec1d48c4b1ffd0ea6015802d03aa27d4a7289c5094e07cc6b0811711d2441472e912e83e700ac01689f5138a24e40868139094e54c40ea81f3305e045c1d4842529ba1de4881442593ea075401594e5005a271449c810d2a6204e40f9801b084a1b3c2c044258752129c01589f503aa00b44e28939021a54c409c81f3305e537408b43a9894e00ac4fa81d529ca00b44e28939021a54c409c81f3305e045c4748285220a449c0758da3225d07ce253912b2212383cc1788e9022e44c430680bb030a31a4c90846308ea0c9a015c1d51a8e00aa08ec4e30d0e1bf416d82a5287259acaa08da10e8e189c0f68856805707540f9842500563b240ea89f509d217dc27b88fd11f6242c487804b09be37d434c8137094e1a34224910528be1eda015c9f503e6109434c83a90d9a047427484a703aa22ec47e886711f6239409b857b0c9a1a14000802b095e147443e81172d260a1414682eb13e65fccbac86870e22419208ec4e902860474146941490fb137ca3b945b1d4919360ea864d1ff50ea632689f5117623f44878867084a1a6409b81f303aa13a4253868d07521a14000952f1dae383ca2f84df0f6f045ca1f81490aae5344b51851118cd1a1604395271b2a053408b868528be3a92342d7fb1fe519364fa88bb11f6242c47288fd10ce109434c81f3010213a42f2855924c61a1436697a90a4234e40008047095a1704a938d950c9a1e0421688f510fa05da342c55911f6242c47e886703aa27d4bd498951a7200040b880871b2a04e40a6907121e24442212c1d5084a3fc2224c559312a34e45249108884b07cc45d88fd10ce15ec0ea84e9094e112434284250f6e00045d5864b14cb1a4c50ec2eb2fa1109689784251da51a164fa88bb11fa219c2bd81d509d2129c34287b7000254bc89a8ed716c2305a3dbd6871ffd1a160ea89f509d244bc89898912d0d112645d88fb1216156422481d513ea13a4c4a97a9226a0004b4343a983aa3fea0f9c1d5094e07cc1d486870d0a440c76888bb2e92516c17588fb120a05c408b890b26c218143db912731da14a4835912d0276378a3dbc1711a72155ca1f468589c61a6409b81d5094e22ec47d890b240a1de42ab84491c0e3b4c22282af0aa71f3c68b4449af52338469c43a983e607544fa84a7075244ac76895392a5e625447e8001224e219c043945f3072045a1d4c1d5294a3fec4fa81d5312a40020f9c1d503e60ea476491032e921a4c45d817111f63734aab890b200644121d4c1f303aa129c45d88fd10ce0ea47689129084b516c5b08116875322ec47d890b03aa0ea476a86932e923734aab8171200644ba1d4c1d509d25a1c0008bab2f52192c34982eb1fa907ce0ea89f5094e07cc76491032212))) (q (ReplayFast.packedGroup 6 0x5cec1d480c531ad157640486188ab7285c0398ad68aa35cec003454faa6e502a23ac57331150ad600d8f31094e01240ca82b5003611d4a988f39000e554402484a7032a0ad427494fb11f62394ae0805d098a23fc95285ff003603142a8861529a603e403389a90cda27f223ac54f08e9149626280c513f511d623a84a70092065415a801b1cda1494c4c8f388a4b012427494fb1206252400d84891e6e3ce4c6797ab059229146fb44758a4a012400d84e929f623f448780072816144423a814b27de3cca292c01b009213a4a7d88fd121e001c34685248aa3131406289f68a9f006cc5f83b5168213a402494fb11fa4a8c48785ff000e006c79b97691dc114960ca943f2816155c2b9851110e65a8a255d73b204111d602484a7032a0ad427494fb11fa21dc003801b1e723caca9795cf0c8600341d38f2310e64fc2231c7a90c661a82228c24f08a20c0a1d4d1f9009600d40f397492e764c6c01497210951013e027821c8127554400340498126001caa8804885b7138c37d87fc81270ea402297a9094e024c08b82db117511263b38d008753001c00d83a924d234aa1d4c0490126129c08b80070036516c01e8d2d0851038e34980e28127006c00384a7075201742628e490892024c7d7444980363ca4253800700ba13147248049003634d4325844911d229947da4449894e001c02e84c51c9238f427488bb11f62394aae88ff254a09440338d3511fa4a8c487864b0092001c34985f711d214fc92e8a1d2e7640721d4c01b0092129c08b8007075211242318dab1ae25f6473a44638036001c253811700920ea427484f911fa516c951890f007a13142fb973b1cee5e8c513925c8893006c00384a7022e012409b846311764e0c22444639d06365cbec44498d0e137c72486452816131428884490f3a1b0436486fb0582118c3d38d732fb1118e6ce97d88893137c2fb85870aae48121d4cd891b0a0ea21dad421000d0ea6bec8e7c866b157cbcc40498036012479c432b8a6e079c077413382a60ed409940498092129c08b832b1a825d948fc83a886573504382832b000e129ca988449006a012c05b96912f92197c33297b1066a1ca41bb817d01a11126003801b1a5634b474188bb0cf6075447e8e7f25461834496432b8656006c24491f92eca0ea47de8fad2f564e747a643a9803654bca98803f1d0654240ea8e7e8657006c003848907520caca988fbd1f5a3e0445d97ab11fa3d34951817d2ee65ed47c543a9800e00f405b804b28be1c14003801b094e079c01480e907025a447da83839412284c25597a887035f24476865f066a0a9c39190c102fa0eea195c01b09d212247408e7d1cea3a0ca9c867b03aa31d447e42db803613a447d88e52aba14749658f32817f1a2c92c40498092006c79a953119a50126253811700920b6c05b91f928be02fc271801b094e3efc49b8fb485b7006c74040bf80360b6cbc880be85b70b6c00d8c911f7d0b6e00d8f308093129c08b80070036012416d832b28be47e402580b707023ee4b6b96910c9e1c243088a0b271a502c3b99537142a1504503432b803613a47428e7f0c9e4b2ca9c851d06550b6e02484a7022e001c00d82db23f2012c05b83812dae0e0c32783a90e123f143ba936c875302dc2da84e3094e25821c1c11714261c2430885eb14150126253811700360124bc88699026e001c00d84e91a5a3a1473f864f030a54e4a97890311f600fc4a488e52f6e5424a2882c92eca147436e86d90fba19e42ee85df0c1e13542b7857105561c24b23404980360b6c02498951f610126253811723f202dc2da85e500921c247eb4049ab3a23fc48388fb121623942ac85e5000e006c27488090706193c3288d992f521484024800b0b8210b4931878128161f9c28889710a9e1d4c2a8438389d25d1a1c0c0b700965b5c01a93e311da197c5dd826b05822f2216dc01b312a3a120cdc7630ce900ae28a85130335001e003802b0ab9011e2848530800f27d4a7a82db23f2129c02382db000e00dc26f8699026e042ebac82cd0889011e1d484a7022e042c16d89f5008e13a42fb84f711f62394481894911fa001c34c81370056006c24483811ae23e141c1864f28a23d0428e8573031a177ca1f87dd0cf21b5a1c0c02b00360e0479c438389be243c169972f0cf21444a1f94d118cd0e064fa804709d217dc27b8903259e091cb0a88fb11ca214447e890f000e00ac00d864f28a25e7c33a862d0a7a5cbc346943f0aae15cc2c38f430f3a287a085c4a7022e0e0416d89f5008e13a42fb84f712064b3c2bd80070d3200ac00d8fb91b1636347bf86150c9e0e0c123961502163d2c80e97c903e71a340f943a985b60e04015801b2f210e06023802b0036324479c42db805602fa0f9c2af2ba5042e66a8a0b00ea2fa2023c047094e1314015801b000e39f42718d2d0d3204dc08592051fc615ac2b48e7f0a6217ac2908ccb0b2252fc24e410b808e129c4fa84c50056006c0038e7d09c634b434c81371d0a193cc4a8e7f0ace50fc34495050cbe12743558cde808f001c8fc802b0036129c02381170c0a13fc47d890b02161a1ca1f81f31efa37342b68f7f15c63d020f9c4a7022e042c00d802b13ea181427f803712064b3c34c8137048e58540f982491b123e24166c4df0d0e2332124c6871b9a3cca0f9c4a7022e) (q (ReplayFast.packedGroup 6 0x1a166ca950f1f8d190e262980e83ab190c0ea810d094e0a94075464d8bf25c42321c1d50c670004804460184fa1b140f094ae8703114c3008cb083ab07541c0863300020bc419184a70c7313141328bcc8c67129c30ed8a902150e0634384df240a19141c0940a85670524b17886d10d64b3c3d0845326f107560ea800120710756a1081150d320acc25381d5021700dc26f810a8ba30524c7941d58002045425381d50002506c74a41d58d0e0a14144828d1c0a07520f2c18903160794957974523cd0ffe1ff90588b030b342b2c2471ce5141665084da876f1904282851a809f00dc3228ad30556079cae783b7009d0ecea6184da85670ecc1594551b10e4012257c55120310c8e19184af1e011546551978d216d147e2fd80f9153513a603a821687670ecc19344af86463b6c1238ece87670ecca6544298052143406843b3894e0126162804887033544360432780023cba191d8f72296092c88042cdb1ee477215cc36106da09a4c2340ebaa7603ac3af8b928567000481d41d5a03229fc01082cc8093139c902868705d626d4a65975914fe0eccae980250c4e1c6438a857925aa175437c4007849a570a000c1d50092000400384a72bea08ec1598323022d0ace00084e92f0201220eac0490002075448d80070a3e539414c832683ab0e040ea82b3000e0ae42578137007a129c21444af894e4fe49ad900a885341146e1842883ab0124000802d05660ae400389c505e2129c821935b03a90e0e80297ad1f950ace1598049000212bc48d851f09d2129ca8a8117000e0e0cafa451f98ee0002257c2b30703129c15c8007319200048299531209d0ace02480010566246c1c0814d000e5544193d73b20090ace15984a7000213a40249515022e001c9fc8381028625b40be8fd885670124000802d000e13a4afa886f04760a14c7081d5a09e27148084093aebe32b4af7401b9d22053474b40018126006c00384af2692006c04984af0176001c01e8093094e006c15988ed0002137419386990572012404084891d3e3a6cb9396910aae2bf438140019176024c47e8867064e006c15c80490a3e47540ea8ee705320224000808a83ab5d9403282b900920ef416c8dcb27fe0754784451f8126147c00d80bb064e0ae42448e9f1d365eac0ea86331d123a6409c8e348a3f006c257c2b900ca3a7a049c09300350c9e15c8e9d000e0ae4c65401bab46006a16ac6450b01006e02484e905aa006c19383af0112000600082b90092129cc1f96ff1d22053474b979701d25ea428f43af85320a44802432785464924045401b85aa012419383af0112000415c8049000e13a424488bb11f62394257851d00360a9c98d97ad1d3e3a2433d81432f7a3a5c28fd2cb1d31006e15c81390092006c2538117018a04ec7448e352f523a621d7c2b900920a44747432785aa0ae402484e905463a3a16ac2b91d3a129c003804905720b541938e91029a4d6c74b432781163a3c1468e9085ab0ae40038ad51d39097623781e7075e0c8c16a825d064d0e0e11d8322870324e40244339aa262d8a15cd1f90a3e0ce46d68dab05721a6400380350092129c02581e70aa200a408b80e92fb202dca84870507020e0c806455183ce36b46d58035028e04ec80286b91f95147e28f88bb00920ce414888fd11f6219c472808900025ea402580b72a12516c82492112099147e2538117265e0ae402484a7022e04ec0a4810506720a4409c8007006a07bc27488fd11f6219c95188e5011200042a897a91a6e12c4257851f0c86174467885650cf63724511904c8acb4a8c148808109d2122446286a30d4a187439a877d0aca23cc49289090c72624c6e245d189ba4e34316863f28fa1aa42e8904d1b921e7451185b08c87012419c82910572154434c8007003631bc1d445d18ace36f494d45518092129c08b8007003636fc38798932e76174215cc2b92b460124003808701160004142900f263654bc80942b986720ae40244339a3f2190c34283390aa21b340038705271a0ce42a88007006a01242538689016e19348274689826e045cc32987f1b86570c36580cf0499190e19c86430aa11a1619c85510d9a1c140038035009213a4253864330ce045c827952f000221bc05b828511da5a42326c6cd0092001c27484a72a5e5a44000954911d9190e319904e867347e419c4633809254bca9c800129d515468fc85508ba305248234551867240442a8833920a5154609b83390092001c27484a70aa240841469415028e045c6e197d8876b05240a39172856b0a344774239832a57c42258171264e0bea024c239076a01240ca801b00ca3ce211cc01b1e52006c79a82b5000e00f400d8049032a0ed431985d1094e1a6438285252a72240c47e92a3047260a447d88e5129219ec274864f319e0754a9794510dae0b24607851d0fba155c7998cf10a2e012c6fb85d7015606340c7860b00ea0344b3c97b1165d08e6025867b09ba00f408284a70c5a4f8c3518285051e190c6c98f8b03ce207c7258029274a145c066849f2fca586465680750471190e4288949319e0bccbcf4633800e0ed415a8049032a006c253863300ca47e49ad8fc28c67006c79b83393196001a19cc339000d17461da8cd28b031f3cb9143b58036001c0248195056a0ed42e8955109ba16022e8cc6f0569161e01e84288b03) (ReplayFast.packedGroup 6 0x26a612589370d0e1bf402b82e3189e137c4af94d721c205c42208bb115e65c143ed46ab8dfa137c8dd851585c648144af85d529ad085610a8f108a272bcc3c0431388ea03ac1db85130a2a0c4c2f284eb0d0e00c495684f7168a0a142c088fd10ce0bacae98d951d4d145628985e509d603ac23a8031076e1b3428a8b450496187435584f70082010c13288fd11fe219c9528d95267e0bacaa6895f018a06fc0de817d17462efc6e78dd107160b4228ac0eb08ea144c18983b705d655344af80c502fa17942758031255a13dc14488fd2b9a41ea289c0eb076e14544d48513244a3c4a289c6870dfa0b8ca6b895f0a263c4a4d4c51501d611d41db89a9244a0bac1db954d12be03140b8817d16e224e485049a980ae313c4d485ff0bfa43acb7590f693530b8c4af817100ae313c01889a9031a4bec34249a9806243aca87814910d61e849c2451588ea03ac1db8515135209942fb92251dbe091c1a182c92a9a257c06281bf036605f457d81431d6126a6b8580570d0e1bf41718c4f29ae257c0b88441126e3b042ff80310d3204dc760950f0292219443591ed0f4206ac26f943f1762155c57993ed203a1e741e286c127620ecc75845158bee145249cc1430abe05ea28ac24b08ea03ac1db868712720994a1f85152e2e0bac02b98fb280e509caf38afb028641e249cc24b00621a1c37e82e329ae257c22084df287e155c2ea8e2f15e640740a6829327da50bc3ce800f295e1b0223ac4751f5a24e42f583b708ea39f4125893901d61a1c4d4826509fe240c47f943f0b93214495285c8935316d434c81370d0e1bf4171895f29ae110426f8961842a2ec249cc4751f560edc07592251f5624de34386fd05c6257c28994d688eb11d479a48a780ae1bf41718c430d12257a289c5d5287d11d623a80eb0496144c45385e52b3a240c47f8851254a0edc1328687287e17262e485148efb14742e046b58df6015c343954d12be579c3be8171037a1ad42e28bbf125b203c5f74925818a185c4e448a7876e03ac23a8513114e489449948a78d0e03ac1db84750496144c132943f0a2a216612584ff120623fc42892a50b930bac294c05712be579c55c84c117be192c46d4515818a255c4e485cb0c29144e12580570d0e1bf41718c4f0d56257c37a844102e2137ca1f85d51c5e3d7c61a8af3203a052c3ed43138ab2179427580570dfa0b8c621895f0d1224741894475876e39b210acaf309be1a1c37e958f116a0a94c86943907663912075c515042a01ac1db8ef101d644f442c918328d621a49528289048a4e2ca178117007e2f42075c0310d0e1bf417186f51c4a1a6409b84df287e03ac8c1847529ba5bacaaf85c90ade1754842811723164fecc2d80ad0c12459c0b5831517e903ae2f584eb0d3204dc9b280ea842b14547b482150bee01acb8b9140842b144c28a83b71ed214a4035824b114e17fc2fe8117042a0a241a18b45285e0b24263803f284e5edc057908702e2228e0a1817a842b44fc80a8185042a228c37d8da8914f5c5c45345138a2a3da403584eb0a2514a60358ed928d6219c47e8529262e3bea48dc14d202d2426a8a811691eb03143bec5b5015602bcaf38171030606f42e28bb1177e1be4409877c8d5715642f284eb05c61bf430e803f2b3a310c05786ab11f514a6a35886711fa567477985291dea23ce16483428c3b323c90443b7876e18723a9cdf301510ede3a983b6856717fc15948ef9f461d9c7d447af8f5e1e02476c5190d75235e01884eb2a4d0ede34384df2cd20edcb504825904a548a466c289255922ee225971a88eb11d48c148a780d6401a43ec6052e2d21662758b4490af3fc41468ff2903f01bc90347fd829a5b023dbc58122060a3488647ad957213023c0c6fd054a643493788b48efb192c33a47698b0243fc146910a8ea74f24c0e45138062144c43745818526160236ed8f904c60d9c29945818512401228ac06b1e59144e1449006888b130c9ee939f00b647da161c5811d0108be28a851311ad085637d87c52ca1054611782628137139c158821502a2026a10ac4e7156d075677e8559274101ae03581d4821700c47fb406b80d60bc408684a7023901ae0008445021651b427382c300720754b11806b042a37743a94215888a042c035946d03aa057c01c82c3178636842418001095e1a1c273953f2c461da436e406b807248ec10a8a5b00d64b6a3b4d0190ec20dec1b483750e261c743ae8deb1c72064c1a9893d02ea2db45b283c716ed1b76222810b0dba07523a9d2052ba22c2236ec03905862f0cb11868703ce4fac39287150e46510a193c1451e8d042e0858326888b07540858001088a1c447bd44458216111436e87118d0e0baca3894ca8dbb138c00086871ede39ec017953f1f463e8445384ef10b22394ae0864b07271a1c17586f90de61bec1c994b3088225da222c4a709c61a1c22282eb055e54b462e969929f252cc91a86f88d8b05047e846339fee40e481f82471999042e319945b00023f9431981d50d8a138c902856d0002129c29085ef2942376c08546c589c61a1ca9f8001094e38dc08546338d8a18ca367c1431c851b160008e95008a50c436246cb81de14da362c1d50002129c9ad8ff68d7336ec6db872e830f061c9b146ab92161a22350c15d20311a2e01094728d1305c40518df90b89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c271970b240a022408ec28513e2345a044c03101120edc021806901d63214191886d259e402427192050ad215ac02b87cf190a010c1db82fd059255344af80c5037e2ae4be095a70a321ae2075c04320320a4c018806909c6635c1db83130086406451780c5103e4024362808d10da4b3c319406980863cbc26f83b700d209940218323041604947808efd042a3ab40a180eb0062023443692cf1db6015c08e86fb06860c0c78382c908a655344af98fb1d7a06fc0d981a51dfd0476018808d10da4b3ca968f072e3e0d0c58082c9280e3af2075c043203200c41db8ead0286023443587a110ca47b44368893259e3b6c02b84df138a3bfc075811d31ae4b5475e801502e206f40d981f927620efc57b4215876e010c034832304ca137c10581251db63c0447985128417015c343828505121604a949147202a4b4417595d325aa0314c7d9075037e06cc8a48143034b179c57d412580ae137c01883b700d209940218323042a04948a381a504160e4c37d84751dee63ea23ad14709be48148d292eb0686353c43688690592114c42892a521aa4b242944393a28e137c975886d259e0e4ca9691a52e3e0d0c86a82c912be535c0c18bb08727451ca0098fa8417010c8469147076e40646b1814110da4b3c66691a50df6635c96a80c503662c020d2c069076e0bac2894125824a085426f92050aae0edc034826500860c8c0d2900907261bec1a18d4f059255344af98fb018a05c40c181bf03662ec423a88a30416425c5cc8bf10d6e24b223ad08f235a050c57d8815160d0e4e26f868705d60abc30042db8592579a0d2c031011221b496784df240a015c0219019029a069466682db0df658dc1a18d4f21be0b244af940727b62bd457883c50d6e2c1216dc0432032053426f8057076e635c16d80c486831e9c32641a5808641d480c814d09be48142ab805725aa05c40bd4125876e01a428982c909be51ec10a92050062099402183230112049443681a5259e0e4c23a86fb06860d02289c0572a9a509c062434180ae40542f397b3124906960d28de7018a0d0223ac4df28f6015c8a48e3707261bec90a91ad05925c7ca1390d687271a1cb8584df0766481436087cb0f8a5094c89865b165d049626f920500ae010c1db9019029a0494bd980c4824b04944ab434192ae0524092c12513610b6e90a8b01059b0b24a03406989be0bc408686fd0d0e015c1718069015e535c22089608473015c6274215808640e208ec05705d64b4405780c502e205f4abb8eac81d717a411c404380d604747fa811d1e4e04741db8e8d023a010c07584e30d3204dcb8592050ef20b3437d8215050a154c42b4215805a4bac437886709d623f410a42cd89c648142b4856b2e161a6409b94bf07250926c7b89cc842b4c0489940eb8d3204dc075411d876e01ac08e82151cf2010c1248ed928d6219c47e87792b3e3bca124c341042b0edc10a811d1cd90856021811d0d3204dc1db80eb0ef23a642758b451d1d047610a806b023a3cb210ac2150086138c90285690ad61a6409b970b0d0e0a14a5f8d17283a165c32d8cf1004218aa10ac3b70086047410a970b0d3204dc07584e3240a15ac2b482cd1e6a09942ab805709d61a1ca5f82db1e523cecb6e85f1120623ec967885112160bf416488f52a99085608e82490085047610a804309c601ac28984eb023a481434c813708ea2d1414287691c26154a289c215008601ac3bc902a8683010c08ec699026e047210ac0430626085427584e3240a15a42b58699026e5c2c343834108eb00bc4374393ae161a1cc06941e842b010c27192050ad215ac34c81372e160c4c343821506830a142c094bf3099085602183132e161de427192050ad615a45b88475005e4bac10a942f10da21a4316800f1126214495281f9267e03c462e834100860edc34c813704ca5c2c02b84e30726635c96a864b0cba03140de92c1297a19d223ac699026e456ca3594bf10ce0b6c47e930123a10c4e3bc87ae842b50a4a1740eb8d0e1bf4ac784e32a76481432d856928861904a0f4043876e010c74680431ff2010c793804300d63fd41898043042a0edc9128b7105d6553407580c48627010c37e82e312be535c0b887dd062617942ac86308627015c62783132a223f72189c2e312be05c402b8c4f10d61e8449b90af0bfe05249c24215ab3a23f44338e2711f6242c481885109d617942ac8057042a0bac1db82651ffa55344af80c502fa1a24831907331ee1ad210ac6fb124503ae02b895f284e05c449c906c80870edc07584750626010c28a8f0909d608545a28edc842b137c34382150526144c77342159e12137c27580310d3204dc34382152559145678589371dba0d0c16498fa80d31bf428a4043808601a412580eb076e1a1c3558265287e567c2f589030b9223fa355c04301d61bf42da868700ae0b8c627895f29ae05c43ee943f0aae18bc318c4eb2d5e13da034c04308ea0c4c075806909d600c48a98289140101a602b84eb0d0e313ca1f90e30aae17ccb339293114d010e23a831301d601ac36686ab135227241258e551cb24544a35828906865c5c034943110da353c0078041008621441c5841d23d2231c318892b0a9a196433a49a9876e03ac23a83131351272607589c5876e48924d4c6ab244a46ea355c6ab135224dc02b8c4f0c5d) (ReplayFast.packedGroup 6 0x304061829b0f921dbc05d936c8537010c2f8811309be202437b80c3032a184c17888090d3230b4506943924fe1e3c64581fb06160c1c65882cf17d60f041c4894d0535030e26f96b48183044c27585f10002030434c8137008645d47348fbf232a030c78e802d255a0a4c9fb8ffc822717c4404804305760dfc08987e10c320c72089c37f09be202402182bb0dee17c42348619022511a61bf84df1012010c15d86f70c2e17c450682bb185a202440784690616214c35a83ef03f5214e429928b0c821b0a407c5f11a22202465886fd059e203c3e589d924d625349468beb18f60e8c0f88ac5216644ac39dc1a123e50dfe021889b09be202415d86f70be21cec30987cb08de065415d83bd05e2202434c82cf24d62534946837f0535044e15d87cf2e1a138c40485a90d6a044c37e431d901227dc6888443250a592cb70831d0649287eb858e2c943b64243ff879309b517262e490c6942b120c5518cb08db7015c3f084eb0be223ec36d95eb12160b24325895f2af61302505c1432d812816b6b89fc8efb5b9c2b1908c8db7015c2f884f30fc2240c47d95eb1292242c32586db0982133c3be4a01816e2014b258183326d27f62c2847e93ef3444bc28cb093eb0a9437b48df808640f244dc8090f9e5bc40b082bb08de5c3cc84894d1a4d11569428d1088432f04c808bfe853732c46168d1118f62fac210845503e2237c44d829a93e75c3473249f184ca0c8c4e6473b89be0aecb5a434b8e760d2a3c5d40b30461e2c9f243cd9a222e242df8cf6878f0f1c5898c0b079230421e3c3c707be0f3463043c796560f1c59249e1859e278440e88151a4927861678cc1102232f24efd2c90c260b3a0afc15f28d927762d481cb0b610f2e4f18a19079627724edc8050ffe0d8c38a928c93b359fca0549d3a3b2394c10849d1914e40a24e7ca0d142e204450d48578b02215a4e4d8f7172127160428b8c8e972e543a5430f861e2c8a0eec72503b925fe4bf96f4876b0ed4b804813a432204a304c8090c110ede3ae83b68137276c04d4943a726250a468c76111a126c626c8f4893530e645ab425587c209524b0d2692fb11cf62b7949285c31bfc1704317880a0c5a0bcc73d02f124de56a93f48a5b15bc296492d807a62d238ec6cd1a3d077638e81dc8fb718143ed492b80865f42492c043287923d601c8e2291e7125498448c799765efa296c0cd0a59229ec688f2c8fab1c5c39187d4914b3324c588ce291475d046228bbe8b4b169430b45f5822e4322235c1411f9d0e960e381d30b5d0d2e6108a6a8093012430485f530e6435a12fc1091559016e028860100b647bc03f410384be0d2c235810307491ad668686b51a1d207e6588c2d05f22faa409c94d2456085a3d7c87302ce26fa3c0c251207117d62fa85e721a918263048ce90be243823b4ccdd0be6311a388ca171436202c50c46fd9a22343c4078cb08093012481f46fb914a406236fc77310890f164f689e3078a2862360c01f2e6d1ad64058d1087a70f4c4f646ab8f6640621e9ca171026286a044c3d30111016602d80588d13350c014468794561b7c59b43d187a25cca333cb3516020bdc58c43db879e0f6c640465d986230bc40c8c148c9b3004c928bec8c6714ac2b784c10dca177a021d421008518c60c583e48c5732dcb748d13101e32ca300c7612de517262268cb08b13180c2fb91c687a70f4c1e38c9287a727641e989e08a5314a46578c8c8a5314a41eb83cb190114a662f83c518d5145633389df078a0f5c4ec4327864e40621e8c441087a1bd21dbc74924c90c9ea0483271f3d0e4e58d8b152ef22c2a167cd111a1a204c65841a5834a0b3c5748c6d078e320a15ec2bd072631f41e98cb487270f841ed8c6a857b302461883d7182906962219245059d01ae2f98ebe80b35b2402c84ba80935b7c874404380d6010c02490268087010c388851500860694aa38049076e0af4191826509ce481402b947f2f8e0e4c1e8861708ea125408392c9243229645208bd48a2b010c04e81a488eb397c96f9582857b0af4021440b892a2f32024c0430e2201ac0248ff500920edc74680491ff21a6409b81a50726010c0d2954728fe185c024840b057a0edc13282c50d0e3fc4c7b8b9914fe0bac01081fb2e824b141f68bbe881717f42ff90b48627112c2f992e88093012434c8137034a0c4c1c9c04309ce1a1c26d856f26d60b1401d93e72e1652fcc9e4313876e0e4c74b83b700860694aa3831304ca0e4c78882c50d0e00ec95d93e714ba04e430b81070ede3a649108e9b1d1e091c5208a588093010c02481a48727010c0d29547058a0edc343831304ca00ec9f38a5d0c2e4b243b7839327d22fb41e1904331ba3f9a1e1d0150ece454a1c9c03b14ba551c27392050aae0b1434383c307250f4601d82c50d0e4f9c27392051a9256921e1c24519d24aec09c803b27ce48b45e395890ede296427f88fd121e29042c4439380762974aa384e7240a0c4c2ab82c50d0e405467492bb027200ec9f3900f04964c5c47e88ff121e4a943b7858914824cfa189d5470f0108564e68b9f176a023c58083c907860f445d68bc117fa0e44205420b8c0640520d2d4cb008504962ff977480d311043c4404380d2010c7fb4069808601ac034902681d720243094089939e27441df89d280d3010c797806901d6)) (q (ReplayFast.packedGroup 6 0x3e5477984c50522094401685ed1aee5a1c06a84a08caf12dc81b83ff0cae3ed2254d31b2e764dec17592d509521fbca1383ba8caf3c4c4bc886711fa21b495e802d052200048c68e611cc600f433699032d0e13fc8dd84c90bc24e3470f9521092a145c2c6c6bb09d34cd4ab444b787fe40dc10190490b92412425b8265179a13a47dd8e7f1ee60a2c31a8b9f17e60b1c24884952b5a24cc2c68859263d13a61488ba71da600b42f6961d2d0e17dc06a913109d2449a1ffd03704060ffc05e922d055200049a8902a87ff40dc10183ff000239ac8c743ff87fe000481585a5898601442d243ff8002195c1ff45c98002172232bc0011cd617267ca8ba7222d0ffe735918c8407412c81b820307fe17222c7c265096e2732283d1e32b4a2b9c30f93ce87ff0ffc7f4442184ea09bc9e384da87ff0004210850707be181432b80010a0e5c2c02b84ff12064b3c1ff9625203a1dec74c43ff89fe240c96788fd121e000428384e1020a18541e086bd257630b409c828f203a41042c795830c7e46640f38e4b125a274c1ff881e8b1f144424a858f0d3e341a35ec08f057e2d2480e814b0ef63c2232bc265096e181401d84ff12064b3cbbd8beb203a18545e18163050a0c0c083872a896f2dbc1238ed287bf5c2c02b803b020a478cad28cff15ce536c3a684b70c920f7c5dd4507b1ba3bca210c4e10cae045c26196692d4260dc3a689530552141c60e84210a35195e27083ef306e181427096690986335c30a85a1211117261019037000246342e48f1321d6138430280f91cb608ecc7b932f120a4d848cc92e52112473c31681390dde0be40d745c989c2130c02898370b4b254c93884ba8407412c81b82030b4a03142e482910cda195c74c466da39e587478945a58406169232bc2911eb117b697d89788b933d7c7da98dd1cfd169606289630a49080e10190368b1b163414592ab1f6a3ee431a86ee8b1b13242768c3329ce473a101c20307de0c2e261803716f60c2c57344bd8522091ca9a42038b1a014426184bd0cb6192c3008037020a080c2d285c907bf387c1ef45c9806e42bc628860509ba5ce22d2c03703de091c31a8c510ce66184af24203806e130c02884bb097a12dc9388601020a43ac7da8605052221f47fe8e1f0c2a30b4101820731f24944af0458d800246347ca8ba70752445a274c307226512768df8f1708d364144bc4455800244fa210c285051e49cc80e43ef800240aa1efc6150c5e335a1e0c6150c5e28321d1c51704990e3e07c810715890e261488385a6fa58ba18ecae70c2a18bc25b8c2d04da09cc163895f19160ef407685330e4a140ca9284a31a2218b43778974862b0cd4a5c858c83d31f1c9c6803d09ba11cc57e95ad0c2215ac2b4929b109a4e940f48397243a086a185d5ff096d0c1e037931e859f1f648f8937684b70ab45cf40c38182237c3f085ed0086030a0f8c7e10bda030a0dfc4df2b765bb20a7c4df2d4223cc60c40c1860e20240a780c1037e1af491692bb039216920dfc03b16a2167c30940c1829e202430c814f00862024183928501821f8450d81cf15b60c7430940c1829e00040218809060e06fc06080eb0f92167c3b78c1926da4652060c1bf029e010c4048307018203ac3e4859f0ede502c9b6826522c627244e641bf816e053c0df81d30002010c4048307250a030427586130f92167c2c9876f28160994167842112be27242d186ad22c6613c597414f808620241839285018217c40618a0d0fc2053c059825b007617c43e782c5258a30b4203880e829f010c2f880c30fc228344048307250a03040a780c503e2096e50a84830b9242fa0f8c8090f9e1f2c3b789e1080e10042028b4918f630b4185831503e22fac1cc825b04c50c56859912b02923dda185c64509d239220a7c0430be2030c3f087e30fbe1d54506800110120c1c94280c1029e02dc404964f061634344f0863b2472341c5f5866f20a10c2e404964f1a1a27840de81cd150a48e45c48ac50cc22fac069838f1a1219b411286571cce22fa0a7c8090f961dbc1de8d0d13c2101c20083ef037a07345a48c7b19162e2456283850e66053a183c5f11012010c0898619008617c408984df101203ac1858a1d05350b3e8a28f9b168a446a14dcd2703a61c42089c8091a1e030c14d880b24363432060c0c10be2202402181130fc2186406141138182044c4048043059e4a1430c85f1141a0c1c1c48d0d13c20c5418d8c2d17d60e8cb2a8c7b03e21d9c7fe43a38c8a502cb1f821687131f241bfc8090edd0c1e2f88a0d0f3a1a6409b8809060e278418a831b185a1e2c5f5965518f607c4888912b07be47ca183c7d5250e1e743ad894d0e7e4a2c41b872f18f60e8c658878f158a322c1df90c70e7645ca167c043018217c440486191012030c14d87dd0d6a0e741678852818303043f085f1060d0d4632283508617137c40480432cfe4864c8987750ede59e4638849d06ce0d9438c801d098a14cc31284c0818720246889785250a030a183c80900860c1c18592851436073c56d80eb063b1f242cf876f19ea152c692430b80860c1c26f8809063a0dfc4fa830a86ff276cb3f991314360724c2c431d808603ac183430b9436074c693430790120c7422a82ce8537202414d40c1854a0302167c809141a0c5414dc6fd0187276cb7040c19012) (q (ReplayFast.packedGroup 6 0x8cc07f8503049e578207fcb430db901360388203009a21e40fb80bd2646057491682a9203201b40bc9583021e47c407f86bb0a4245ec8bb8bb721fa420a0bcd0190c5a493407f86bb0a4245dc5db8c3d210503fe80c8d030f5640d2036d5370a62093cac1404da04e080c0388205009a01b40bc80ff18e2148467d821b1f463ea43088cf707ae3404337854d17c601dc55d43d7872e487467c421b98e2086c81c40ff8406013403680ff204e14842db8c2681ff080c026828501fe3e448bb8bb70ab20a9c80c814d07ad03fe1018071040a0134036817901fe00dc1ff80770fd50ffe1018071040a0134036817901fe148467d83ff006e0a9c80c8445095a3e8a222c511050a086c22244ad809602dc4b0807904d648742564445a33e15642f1814d2ae90ffe3af875b095a390207fc44501fe409a1ebcf910427483464440ff80ba065429084d3157633ac1cb854918f233dc309883f106a03fc65483d71a0505e624a864702f212548138521042603c4b9a42138a42134c55d8ceb243215241ff417982f2084c2dbc2911e5d084e6138c230a7e29b403989d482f31114109862d0cae48643b98479054e16da07fcabb19d631e465480ff02f116de80c85b70a422aec6758c79195215241eb8cf7106a340a32bc2a72032134c2dbcf9122ee2edc2ac97a325ba3222036c03706550136102820300da01342db90390f963fda2dcc6110f8e2daa256cd010cd233f2026c0370a6214dc938871906ce0ddc02697b10ee6098c597903880db081401b807104061254127853100da111603984ac80db080c12785310b6e11141cb87410ee60e7432483671e5e409c12783d1021640e42dc82c719b618b403695bd0c4621b406892bd0762054cbdc86a88b732e7c61382470d75111610183d10c5a409c12785310b0a516c22245b780ea12b22c2d17b09a7148455d8d010a9633aa256ccdb204d111637d903c849f1c64c6d4205806e080c1278205095a5784a9b87eb1b5e0e5c22244ad840601c4127820509a662343238bbd095a1d7c4b093e289a700dc32b4205806e5554269820d040a1b2c2c2829118391616a5b8f90888b561c22244d3abc254dc4aa84451242636494744adb0d21116a5b917a879703440be990a878b14847c8424f806e01c404bc04b016e55bc05540719fca093c04b8071020e1ccc1e2962520320a3c1548a6c878b099419181070e66297a038c203049e025c1e286150bde015c1e58423095a01c428884951a0e0e3c4cc899b1dfa1f54616869b0d3e134c8cc8f0480e31854ac184231d2a40e41288beb160601c49278211158a49c449a442384ca0c8c5f543cba3c656943a694c519fd0f1626295a52a6e33443c581070e662a92199c69d2fc5025e127991f012d0c3e27096692d4248b49cf844511e5058e2c28422812f093c01d8203061e54dc0589241245a12b450485a70b42058c04b8a0d203216e42db89c314362a3422083cb06660f123e5c6352b290c3e01d9583016249049168a03050a12b40b19019061e27b422585f50a421f2c504430f861e2d748ef804b00f112b630a84ad14191f5615f808f2032052c5a4424f849e1f523efc0f9135d1f560628107135e1ccc7f24627ae16015c05588b700524a6c93884db0a4b613c260424f849e149426e96690a2e130c4aa874d279262a4b85935f0615149612784c30406185466b84ad8bde178c86a4445841a1112127c5250406093c79795372072409c10dc03709de14846688a09092a01d467d8be30cde19ac68084ad19fa0e5c473862710ce086c08595bc8f9714c438c87290faa1922127c24f1e5d1f26a999466849f080c12785ef1fc91beea3e929928cd093e37d84dd006e127c6788203049e33bc5068073158a152c29f8d0d19ee1d043b983670a6d093e30c9039049e3f92198c4cf1245093e81382910096137401b849f19e218b429094a10f9207bc9c687cb0faa309c5048213041a01cc63c8be315760cc458e824f0482152c07a8db91162340445e883f088e32a23ead88d0a6e0d9c0778773040e30dc2a58a6c8f97308c67582072e611f26148810b2b7a21b443292bd11ca242ca3e86a312b6133c0079695097a05c48918c5920d11e2e29085f48df7080c30a90351e5e012c37d83a9052202042f1903d133619eca518eeb1fc91bee813810b0102178c2ac86fb2b7a650481e46fb89de156408589e52b791a860f084bc8823104437d44f3ae4200a200cc285051e1a8495d401389e60914017801900251d8e0628bf88eab15642e84013a8fa230c009893e8e77106c4f1473381f23a5237bd66f12f11af60248a0c8d771484889466d849a136a32bc04b016e01ea2c7c01523d112de076974887ff184467b43d185160a447b74203a01a412c10183d1068e0f441ff8203096e02cc2c7412d825a00a225bc2651e262dc405989cc87a340dc00083ff096e00f432b866d07a2080a24ec0570ec619d49fe945287a3015c01e81e7005249c4260864b07a23eec73f84a904a230cc7dc84f90cf6240c47f894910a24a94b5886d711b60b243ee8be32bce2a1caa943d180ae127426e83d105223a64b0e904c87a3015c349937b09524c7c1e88e2e893b1aec8e084a905223c24b0e849c8d770a4435d901d25c2053426494148d7715ec14880812f5a0a9cb9d898d093a5c9cb0e96fa8cdb) (ReplayFast.packedGroup 6 0x5c2c27091990552079cb11802911ea149c6a1863f049a130433080cd309e375a026c013000e138400c862f00ae00ec10184eb09f623f443b86151332266c0268fe723320aa484481e7185a04e4014828f018e49c4a4784c119ee192c0bb91731c12427a026c99b133213ac27d88fd121e23ec27085590b6655fc33c84db009a01c484484cb024e149a038c2bf104230b409c8332809b138426d91991d8e43ec87a908909964d5417382510e8a2ac45f54019800e080c05992412bd20ba4506804d2f75001e009800703aa01c407f8018800f033c009820309d6000400382c3022e17cc0f442c3800e006416182ff89ba60da161c01909862dec28e82030026033c00382910586014401b84eb2fb6219ca3590ad0be6599c47d890b0b8e0c72161c29109d61794b4992ab1fb9001e00980cf0032080c03881172cce23f44338b630522022c27585f32d260004082902909ba4e341d490310dde18b4633851730e236cc003901680e3006403880cf8406004c00c8e6b03aa13ac0008e6b019e17ac0f4d2ab1fe9033e27585eb09f623f414888670116033c26e8001006e36cc6d8903303d2079c30890170d96283466b8cf708d601cca8c8ac5092a15141eb8d0c819f13ac2f584fb11fa59cc004829110ce022c4338001010240a44e885b32c4219e4ae19016803300640678e6d1e4a031472840cf80260064062829113aa080c27580cf0bd64aac746829109d617ac27d88fd10ce022c153983e80d7179403542b98c6a59f4904401980323cec1018013003213ac3ab8ea08033004c101801905720b0a167ccff2f5e257a161c26505862f342628057059e18442f58bea859f13ac27c8903259e261c4c485eb17d6579c16482fd051662ec1758559181a3dda15cc4eb019e17ac9558e8c83ab000479640cf89d61d5a00cc01304060064262803d0002033c73c8f9704a217ac4fd8bcd19ae073c5819555154a14dc67180db8a8a3342067c00109d61d5c7494019807a004c10184eb0032137430880cf01b6567c2f589031332266c4a481e7060e015c0148e8524e219ecb938cf7098216eca5540db819e184426e803d09d613e448188ff10a24a942f589991336015c0f38307005249c467b84c10c96036c7df8177b2325c9a06dc25111b5033e10d8611271a137401e84eb05221d5cacf88fd10ce5c2c02b88b703ce022c01481392dfe033c2b684672b410066009820301b600f42f0817709d6178427d89031292079c02b80192bce00a416492710982192cb588f3883730a9c15c970b00ae0064af3821505ca1304a01862525ce2c0c049417789d613ec47e886705224bac74b84eb09f623f44338291011656f400492eb0102050c2d98e890cf2570c0ea40db8026080c06d8f3109d600f418784f911fe4a9447e92a3121e17942ac899913365c9c462970b00ae22dc0dc817700323a120dcc679007a0a1434d869d1a0e343c24884950f1a136c1678b5f08e61434108881e82ef015c01e81b903ce00640148fbf1f1e49c4128925d19ee14fc03340db89d613e447e886705224bac74b829109d621bc00484f911fa219c97594150102240c96781950bca156444f962102865c9c33f8e8902fa2e244af82c905fe58ac20f845911b225ac43d87e702ee036caa1430f8bd6335a16dd46b1ff10b0ec7b82c283ab0a44975801b011506e61538c2c82f7140c576407187520c2a009c0132075006602b84a8802701c400c834700250136754803d01664d1c02b9241245a55344ab8dc12bd206d40c0804d040e00a493880d109821c9422d8888809b138472f84751112597c403401980e20134009801902f600f410181b903aa406414784c530521e046bb41d583aa086c8c091b31c8e3c1a10dc8a108e6184442581e882f73cbc0268e9500e20134009801902f64064147903f09ba40e43088057203209446a7921508860b244af8513280e060c3628b01060e2ac20eacd7d1f5236040f4417b807a5c2c45b81e9207d0066009804d00e2080c00c821b20320a3c0bd8e7b1dfa1eac0a6808b10d6482c0ea417b9e5e080c038804d002640e4128801904364064147921505920b6c4af851302e21df4193817b21190b6e4bc886b241615642f18c888467018c07e9580843716dc74a90391e5e015c1288d4f242a110c16495e712be060c81f82a72e762ac45cf421583ce5eb434440198406013400c801283733bbc26285210656334200cd039007a131474a8251179a2c0caaa853719a2006414883c48033338c5e68d77124208c491f98d4802701c400982e9009a0994191807100260064270821b042a30fc80c81b904ca0c8c5cf911d0f96346412780b3268e55342bc8d4a842b00648cf8c3f203206e63d58bfd249a560c3a482148027086c026832304ca01c410183d1173e0b1c00990391d2a06e47d48f6f2b5a102c3e541b980ae0c8c1328979242a21b44f882c910a2257caf381b90302108c52f85490a9a2f6424e8bfa8027015c1e8832304660b6c2ac8e95061e3dbc2f186350846004caf382eb1f4d0c3e02b92150592579c2f1842285b73e7c77e911d12f221a425e92a51bbd08ce1918ffd1f46467c2f18057242e0b6c211421b809a0c8c31c42158f2a0852109c14d04250816a9b8531049e31c2026c04d02f3169407f415d817a0c3a07fc4c300a200dc25d87ed24e2)))) (q (q (ReplayFast.packedGroup 6 0x33c34c840b026e080c22290150c221f0cc9581bf2a0a4b0c24a8645012d11167358001008623e481580010889080e20580cf0086116c1e684550102080c80398952025080e8b191530406450222dc00108b60f34815445b800213ac1e684458bd64aac21acdb3009e3fd2205d0371cd6102a214d3c909be18443e19455074a07044a898f88817033c20590273152148481f8dbb0c221f0c34681bf258654dc24a8cd08817033c26f803700860f341e2840b235645e48d3864f016e284a205c0cf0846137c1e68043207a012c05b8037078a102c81c4423879a409a205c5210c9e33f41efd88d0a6e153c03c83672eed0f3626f84c32cd25a84320817b0a350f169f1865f31b212921c1c64f0a4233f2197c0312cc9080e1979262837306e44d940cf819e001c80840cf8406001c067838320120ccc02b991f1fbe17ac083900f2cce0f7c48188ff10a24a944838e8f01f2019c5148ad1096a2aec1e29583155e18b4bab43c58a2212542aa866f159d0e0e0678007201201c4199430f800243fa067c383000e033c0628fdf020e1f7c74740cf8406001c1e683830666043406784c30c2a0c3a1c7c1490be613acb4996c123e61a740014383800e3ca41e28007202a0e0c3e384730c2221242dc95ad02c2137457e96350ad6160cbfb4383871e0f3410183c5000e402c27583bd0bca3a3c016959f255a23f414b88671fe2389c1c1438f879a001c1c743ff80023de21eec2970b1e25621e6c00720110f1600383c50405033e067830a878b0f148048f2909d617ac1d784fb11fa219c9758e8e878b40241c7c17906650cfe3af84be8667000480343318c2205540be979703ae076c23c9252865715642f28212864f0a64794430793363032161d74500b5086e602872e842b13bc47841f79fda543c79b41c58fae28620dcc84d086a210a00cd323022e00dc3ac40139f322d1488c40078032001c00980d9800240ba00cc019323e006406c800700260ba40bb8e9c836f515c260417782ee413a06cc0070406004c06c86150bd606dc78d838f21e506de74e8177b1ba3fb206cc071003305e400c40cf89ba59a428b84c3256a1d349e484b926bd00660678007003203140db803d271a137402b895703ce00a431393d93272119a067c0071e6e004c0038019040613ac2f5959f255623f443380d904ca033c0bb913681b3415410d9021051a4bac74e401982f2001c00980d90032080c81084eb09f623f443381b91f5e3c3414692ea83734084b108f36836f099406789cc81b300643b18013040613ac00c80071e6e4aac7ff803d00ae01b4b9d82a7098206dc5068c2d01b21a54c2791d9150e228a06cc2a72e76495406c80a3280a0f320dbc1b90c25033ec7b95991e3501b601e82148033004c2f58202800f004c10180cf0032001c0369323022e599c2f984e1148501b606780070026080c0368117036e00041839028836f18bc08b861507820004814966711fa243c4cc899b113e60f409c808f247a1a74616406d800e033c101801300320b0c036887903ee02f491685eb032a282450681b70396071430989c313da26bc2df838b1436209c546873b14310c761478c86860f599c47e92a3121e00042f9804d202d0b0e43a86150c5e02c450642498e261c7a067c019323e001a00cc0070026080c00c8249019d0afe9ab8e5a849300eca6a862d05d2045cb33800111fa240c951888f259e092477a96291dca0a3c4698c872b8a0b24bb68ecc8493092412dd8f71cb50926b338903259e0004b12902d0ef6405a09ec0012051033e1018013000e006409e82650002092408b85f32cce23f448792a3019e3bd47788ecd13260a2c123825b1dc9033e13281170be6599c47f92a511f6242c48192cf000263dcbbd8989130e53541278d19019e442c8b59167000213ac2ac8c0d22de1a0430e40cf89c202740678579263d092600980010406001c00c813d04ca30fc12485e52b3a23f448792a3111e013488585511dca45ac145861d005e18d4b3e424980023bc40598248827b13841a381170be6599c00088fd11f623fc95192a523325354316813d057e0a3c8b3916b22de156433d8c0f00064da477240038006002444f42bf80021bbc35491890f5645ba09ed66711fe4a940008e091d26033e000902d2d06000481890292f563f3a00cc2bf019e0064003803b0026080c18e962905860a2c09e42c3807658a42f5810509d613ec47e890325464b3c42882c30aa213ac27d88fd25465c2c02b832b0c5a560c1838c2d141a023c193432b89d613ec47d890b11fa4a8c37786a306622722193c03b2c5213845a483270a2e1464126835709b631ec2cb83e31a1d0c9eac1932b0b590b0e01d962904ca2facb8583070586041c52f431d8406004c0038019019e00ec15f85eb04ca041427598f709f62fac47e890311fe4a8c9678851254a5c2c0339629060e0b0c145828f1ffa637485442c381e227345cf8303011e1cac1618b00860f138428b85190b2219b2161d58317b218b435483dd0a9619dc86242bf800e0ba406741778c222faa067c019000e004c101807100ae13ac132862f0c2a26644cd84f517d623f447d97430b66242c2ac867b12462722038c057007613840599347245a55344ab8271030209b421484da809b5e8c19f925c8033001c00c804d271a589402b803b116e) (q (ReplayFast.packedGroup 6 0xd347964249837e025c0e1861109ba516c38287c32d722b4c80c81bf012e070ca2d870528be40dc9918f2f1cd6409c30884dd0f865ae4362903d20723fdca3382c311cd06fea2f8e6b28b606fc0a78e6b016e012ca2f80970e0a0f0c47c914722962c8489d914f229215642f1852128ce23ac48e85c302e264dc9368a06837f025ca2d87051a6639aca2f945b11f209240df81cf8002405a0dfc30f039e06fa1e1c03707bd073e1878f33039e0c3e1469415000205348144249a0320c3ca2d80970e0a517c1248f2f051a042c046886511ca40dc211903928ce40f2124d40b0492013a1dbd0830f92424216ac14d051a022c436886b257a482c16a42058986014425d852f146e1fe410243a5a5c2133c109434d851a11aca0a430f827221e43d942d5829a5e8c5138d568587219c60942c180860a6e27187c30c22045416096c72bc62bf41f894050ad615a4b6788470eb618f212cc28d05224082102c0510c0200d416141d3848e1f220e8c867065d073e79a98951e590736986902105223e1a0e1c70b00861c22081d2bd2f45025e735809681830a3435f4097812e0ccc8048097818202dc02596d70206025c40489d928be010c50081c307a60b544fe40c18206010c0e6945f11c6025c060945f016e00dc40480010386180c88b93232cf24aac1e141cd8206025c40481cd039e0b5480c844d016e012c50289ec839f040c0e68037012e2024b3c8043016e012ca2f8a01139e1c441e987cf150a0744a318078839b025c40481c3816e517c9648fd6820739ac081415d8bfa17c48de4103820600dc04b880902ba070cb3c80b7142e00043b391928387025c0ae8809016e517c3018fd682bb40ec081c15d10ea057401b80971012040c26e938d2cf208146d581c309864f24b5096690c7e145c0e981cd02c20d342d783a5039e0a6cc7c925f041a0fc20e6cdab03a640143d281cc83a71374b3496a1098601449ee939f11e6096425d876124a259ec8f741cd89ba59a428b96a10c7e00dc4049679271a074c3e9859f0b4e0edc3c789e1039a4a0cc7c820d078d070e0e18333040b02dc187879d012e040c01b880902ba59e4a2f82050e210c3e0e18097020600dc404815d2cf239ac05b945f040a0f441e18291061e28621e8c15d016e012cb6b80971012517c1028103006e59e44fe83d28787000450b87671f2d0d363dd87cd11a21d7c6ac41c3816e025c0818809006e59e40e18a16861f275420283d2840b1d744b08a0083871d9c81c410382ba00dc04b8809020602dc1a681c30f460f0c50b41c3812e20240ae80b714321f5c0e18205273d070e04b8809006e057405b834d0206070c0008a170ece45020e1d0090207057401b80971012040c0e1879d016e0d3404b88090c06517c30981130d6a1d744b041c3812e057405b81c30206180c04b8809006e0d340f382a71c96012ca2f92d10c26280408989e10fa21004323821c840b130c02882052bc2191c10884bb0fa249c46a1878f12cd08163a4810f0fa1070e04b88090fae286404b88090fae040c0e181d3898633920e1c00110121f5c3018d0f03a632fc22690168207025c0ae8037101202dc10281c30f463e7c148834d02060a9c18741c3840a02dc04b815d101228640f382a71c961f44c54871303850d3690f894d2456486464a4205816e0812187c8090eea25748cf420b85222752102c475012d070e38c87170699057604b8809040a02f4991993b0fae12fc04b8205017a4c8c404993b0fae070c0ae93230c0602f4c9d80c9245a0a1440487d709c200dc27a88fd115a000425c41c3a012025c05e993b20321e9443c8809089a32fc0e181cb15b2343c90d854d1a45081604b83d10892082c1878e6b0c0600dc40484910c1a21fc1028f80892300dc4048f812cf2627a187c20b09ba025c22483d1061e3fc4b50862d2a7a21b443392bd11fa12a2187c44907a20c3c22483d1000254f443388fd2b3e517c89f420b88920f4404b8809041602dca2f8fd6889340241e8ce6b09220f4425684ca840b59e41028448895b12441e880970002180c27f8f971206214425644cb80023db2256c2470ece18d433b44919cd6025c1e8849100023fd2248d30b28d50f462568037012e202427e84912cf20f4403984cb26da3ff2265c097095a0f4403b88090a1a40e21e8c4ad006e025c40484fd09861244b3c83d102c215242658ff68a932024b3c84dd19e2093cb5385310a921d9c56b8cf30a7e34022a4c585234d132e01b88092cf2125481c87670c6a34721e8c3d120320b1c3d28a6d186e30e42a6854b185a167c6114491901244748cf8767099648ac24844ad89fa025c81a8dbb1b6e00dc26e849f101239aca2f9267204e54dc81b903d140212b2286c767099513f604b83d11fee40e412387670c6a19dc91393d48997091c3e5921917f512febfe9004897328643d29166895b1484c4244a9ab7213f2248c075142d11d640490190fae5ff20ddc60d0375116e5ad81c91a1d11560009030888b12ecaff868888532eec014440b89ba217c67843158f5612242af82d31182239c48683148407288c24f4097a8be025a0ddc56702fe4c1c07485d881371a4c0dd8226812f033c04b80bd0135053e8069013201e62548034097819e010c04b8203029e0f342148f3a8407025c0ea840a837f00047cd4097806e) (ReplayFast.packedGroup 6 0x1dba245c48b033e19ec276857b305a4e4cab988fd11f6219c38781710af62af49258aff1f8e47ccb9f43c389be19041e1448ba72613b4c1695730af61c3c47e8867157a101479b446380ae1b3431786151376028c58b846f03260dc42208b4d0daa118c5a3446f86ee03b426084638cc218942824405adca4f6cc61440189be546ca1f8401309e186c260852b147624ba200c4df017e1764a1f85db0a56513c4008a3b0f7a1b0a1efc57b0c5e18545a443d3adca04ae09598c287a300ec34693e709c250fca5d856f136200940f686010e5d0d660f6827c866b03e4102432d82863f620e7d4c107a20cb40cf811701760d6419a98112692073c7da952b1ee5073e2f2959d039e23f47c58d311ff90cd60cf811701763e1c19a98111f290cd60cf81170bca567447e890f066a4e747a2435987a2067c08b80bb0cf60cb42bd835907be0b6415098c107a63ed449981ce87bf011405d93ff059213c43278f3487a712242f2889f039e020c7a6435987a2067c08b846f077a02ec33d832d09da1b347cb8d751af213142fb8e1d11fa4a8c231835905a610147a243598d32123424589951322263c38188391012265c1ac879f11c10f46a6083d1065a0f4c7e0806487a73ef42fb81ce87a35304796832d810a00b4000832d033e577408b83d122d64cec9a4910a87a30214000857b1c3a23f44338abd25d604e414282d92bf22742196c4ed121200041968e1d11fa219c48d8abc865b00040428e1d11fa219c55e88a71c3a23f44338abd0272131405d857b1c6a0364724832c8787513c1d941f783ee62ac2008fef2a22219c47e80b92ae507de20082e303ee0f4c02b895f2d0a05c424883d10bfe0f0c1ef92bf120a4d8407c906103510f7e0c68f3287870f44171895f02e2015cb42857b09d653ec48188fb120a21444859361328e1474260864b078612e41ef955118ca3cfa25cd05f270d0f0e0b884eb2d0a53ec47d890b328e23f448795c711fe4a9448188512aa2192c1e194991ed6092c46d43d180ae5a147b084b91ebe640c481885107a2092c31a867723ea1d9c7b344b980ae5a147b082e312be05c4ace890311f623fc428890b254a0ff428e84c10c96236c12583d089230b8c01684b90bfe124225cc02d05c6257c25c84cb320a1a12265c18d1fd10e9614c83a4897300b42f285592da6084ca9e86852aa2526485444adaaa242ba211d5511ff90f4e1e98422895303e40d48449910a221c43b92a52f1e0462211d4c103a90f4e20081172a220b8c5968869254a00b40a4844883ef0b8c02184010952015cb4281f71ec63ef41e9895f02e2092c2118fb7031a3d3c09f87da8847599c0dfc1bf11fd07de17184010952015cb42804303ee21a443596d3254a1e84aa8895f02e212b42fb80430af62be401684b91272108c25fcc1b21e512e62118fc6882f010c8e6912f082e428a256c02d12be010c0c690ed0bfe052421141f7805a07da254c043022e2cb400084a929823e62254c2e3005a12460a4951108eb21a4952844990d61e84211c0f90e1a4dcc0d44417849648249b989388803250c20098aa880b0b6415098c0865b02ec0be992108de054cc1081db2ad60cb43094401a726000405d8401000200b427585e5273a282c8454401b02246421fec4eb0bca5aca1f8d4c32d9d084e14c821287bf092c9e943d3aaa23dd21e8d5511ea50f0ea4c8f8a876f55447ee434d80863fb2160c679271d09262ff92bf11fa243c951899283bf19ec2af84ed2baa303447e88fb091a122c48793750b16496c3d481de840b54e4a79933e83bf1e7ca4841cfadaa53b4aea41bfa54a4e5a0c3d53d10ce23f443692bd0c6a56e4a7d41798f32136a0b1c1c30c2e1af20a7c4830fae217205ec04b07fa058c03c4097831a5d841378df680b70a341478fa480b306fc04b8115038611cc02c84dd02c21f1c57e805b0582061a02dc059012e070c0df82490e09016602d81cf037e02f40ea83cd012e06fc05e81cf00b6053c0e181d5022a1c141028058829f053c1e68178829f06fc05e805b03aa073a02dc1cf037e025c0e1945b0e0a016c1a696c703be053a1a6c09700b6516c38281cf079a0cca14dc5f71415016e04b81c3037e516c38287c509be11cc08a805b02c20a6c57e8187855e317468b8b690831016e04b945b0e0a0f34a2f81cf012e516c38281bf11f22b54000805b0bd62d1488b405980a2180402c40ff8592192c495405b800207a202cc7ed0cb61b942618051097611cc01b811501fe53bc307852b09aa64bc3da818700b22de41d0805a839f073c735902683bf13749e48afc839f06fc05e8f2f2012517c05b81bf012e070c239945b0e0a137c3e281cf02c256b457e8611261e14642b581df2a4a562a0e7d45b069a517c0e79036869b025c3828ad5037d073e04b81c3037e516c38287c509be073c8cf911d2346091c3e4862d0d1a2a020e7c1cf012e070c0df945b0e0a1f1426f84a70d1a0abc364862d069a050c81e90390c9e3fdc123832f0ce6245c434434da12a42448348247076d0c3e26e8aee849313742c141cf837e025c0e1815308e6516c38287c5055e105a05ec0bd327506fea2d8249037e073a161d3e30cca5ec45a8837727bd073ea2f8e6b029d06fe1248e6b039e09240df80970386516c3828e6b28be23e430884dd0f865ae49918e6b0002))) (q (ReplayFast.packedGroup 6 0x181407c82b7ac164cfa10cd66d033e3c9205fc10d09ea02fc15b9044817f5c2c02b83d304ae411401e84df017e08621e9d66d09fa47248729129066a470a15bc4df00ae60b49c9838d07a6124210cc2b7281619146d28219177638c227ec057305a50acc618bbb2e2913d682384f5033e13f428284f3807a015c16c982d2726079c27993528a0b4e4cb3b90ac89fb067cb3685612a72587485688fd0532219c86182d9157a558c43944f59f62067c9c98f5c8437159c26e8467297652943068df114465a9c2d48139294e2af42528867003e23f439e96fd043513c66f88a2285bf159c26e8a23272a14ac16f873c836318342b384dd144652ec9ca96a70b5214ac0b087d30bb256143fc81b110462ab20bfc17f2e49135614b82992221123614b829922190cfe3b0833e88e316c4300929a88df17ac30290ec878717ac79940cb8bd624ca001c00301963a3a14ed29516bd032e00180cb0665092636d9314800b0014006950a8197000c065804307860b7414e814d08de05c4124900f09fe23fc48292a526c24cfc7f88821027206a47ef4249a00a3f7c124901088df5e6c06543c380e20a7606582eb0a26596414e434f9f0a1b6c7bf429db20a0d3a065c0cb07860b7414e8705020e404c0a684ed130a13d447d90112eaa3f2a1e8c0f921790a761e883c3053a5c2c0868463021a0a820a2c14b028a3f1a1e8c0cb078615ec062816710e6041c0a689a2853b15ec06587690c2a0f44270829d0e0a033c4048a1d080f0ff490d964f0df90ff606788090c2a277c35a84832bae101c95d429d8af60f0c06583d109c200ec04286150ed2015c34c900f020e404c0a682052baa2b1447f8709254a241c033823b08e20ef416292c50f8a29ac564829d1132232423783fd14522b0a237c05712be29e4237954f159a10e454744718af640140b48471091912e602b83368787032c02b970b097206342b9984512be031427091ff020e0534c2784c10a3a14ac1e18705013a0b74270857b021a401423884d5146a14449eb958314da4e5413c8747152a0f3c56c43c385ba04341e195830a22135216ec57b05b913567ef80b92c0253ea25cc0cb0af61da425c8705019e202430b8107029a2b1225cc10d2e16122c1e8448d820e51b45188afb01f2403c12590a6891700eca3982b10d1a39949f3920288e3052c7ef43d1819603142bd87690c2a041c4d5814d81f23f7a065c07108e205340658d691e52404c01695dc81971a64382857b019e20242fe87a309161f5c0a98057284e05f41d88c5b025e15dc06587d107a21c5caad448b9012184c687414d829a11c6809953911fa219c7e58e271e51118e26f868d055e630ca8d94d11fb50d5626f805715a61a3415798c329f2328433084c10a1214cc2bc83670e2a1ee43cc83550d8e578c209433792be630c9ed8ab9291a0cda202c9572a9a015cc6182e519422ae4a67414d829a4042200c6db019d053691b8a2102990f4602b83d109810ff6c2791db23f90f4693885330aea04c21a7cabd1e510536802900d09d617940a68f288657010c80842dd8bfe1ce2150c2b107a1088e06780eb1419053601687fc8007000c0a6818780023a4a0a6d4c10006088c021814d1d3a39b411c82a10bee015c17180af02e2061c16e91ca830f3acc0c3832a85bb219c43b834f2a1d0a860218ec51d862e9c44a414da9321b3402182e300ae02bc0c68e6d0af60a840a68ee8854308e4092804305423a74109838f20390a8675c82131d89088e001939305420b7474f85f70af621cc1fe84010abe088a16ece9f05ba39b2111c2231d3910067e3819f1d690ff6741819f1ce10e36202982c8543000c1c684711d3e4e4c276812505b20a84c5c98c503ce57e41fe8139033e39c44d696c087fb3c547418ec511ae3b521c6ce9f27260e341efc19f1d150e36c1684051d390caeaa88ea4861b3a0c73f8e6f0f5605148f9414d861a39b40a68e9d05321eac195808b10da4af478986a90c6a5544769430d9d0a3c7c78b829906550b762fb84ed27ee3a3401882dc85bf008c26042dd89f623f44338d951d110aee74c85e524425b04288803128163a32111c08109da303400496c083ef1a34c2e4003a982000a0e7c95700ae1232001c1f7039e000c24541798f2e05e2001c003039e4e4c11185f7033e15ecaea88fd10ce11c44398e2a8447000c0e7810d044617fc08681cf0006088c9c9857b057621ccc1681711c3a24149b093848577073c238800284474e4c366857b1fda0aec111818d1c3a3f1c47e88671c4e3c92111c0572e160c344af82df0801035e07c8f628007073c9c9805709da15ec31782dd0cf6067cc1695d502e223f448188fb11fe219c4a4890b254a12e4bfa83fd0ab2000c2e2851d181e1f94260806300c2192c1c680d72d62088c6cf923285bb073c9c9857b0c2a18bc27682dd020e0f7cb7b8983130260b40b880a314f263c443384b90da616ca1efd3930af6137cc5c887302ce118c18683de89733ccca888fe8892311bc16b819285bb073c9c9857b0c2a18bc02b86cd12ae041c4d596f709be0b74246c46f0ea50b762bd93930c5e185402b89570312553416e86cd1c3a23f424684c12806556cad8871731b21dbc62489fe891b15ec317861512fa25ec276853315721c64281943f13fe19e4462854b0afa283c1e08a111066) (q (ReplayFast.packedGroup 6 0x5c2c01d84e12c52288c23390050082560ca538a890c5a2b641f08862823b00140fb811d04a64e3410284dd021a000470982cb3199094e00281f7023a08140218253000243fc8a18ba72281094e1ff820589ba01ba0bfd70b00ae1374a9f98fb08be1bac718406f80ae1a4c17592d1263e4b54062806f0386223208ec0050666043400281f7023a0974102817f04a50976b8586452816541412bc2ab1249094e8b2870522ba090e2009538840b001434c8705040a033c80995390db64032102c00503ee04740bfd70b271a04342b398fb2aae613c16f411d83ee0014199817f20264044b85810d09da3ca4b4584f911fa219c55e8139023a1f3c42b411d89ba0474b5285b082ff00040bf82051ef105fe0bf86990e0a033c12182572a721b6c12986352209095e7c28ba72211094ea9c88630db60d3c14b910482ff5c2c02b869909ba04342b398fb2aae1c14132984f15ce1304295852f272a32b4138827902fe12641218b2f072e1cfc1ce81a508264012121d1631f0215847fe417f84ee09e401480d102fe0314c22415f82be117211cc48b054108168a2967721fd07fe0b096a683ef0014001900a827b4e4c09e94a503ed03760328e92800b001406e8186826302ec12e934881bb530400280031d2e0374aa881ff008604c474d41ffaaa208e4b0182e312be5c2c02b8e7109ba181427f88fb12161a4c98f82432a7e155c2b6802103da44e473f8e6f0a3213acbc1892319e21f7437f92190d620c8474386190c5504c674e8ba71d1903760868003000a3a5c1028e9d27260f7c74f40db8bd63c2205fceaf28290016a60800480830d5c28c874e8017338c06d8aa4800b002c00280010086000c4a18041205e0b8c00080bf01ba04c427581b7230504c60db802d0c5e095c95640dd822e0004016860501ba131c2759087027612a455e817110d202bc95297e881bb045c0008c9911fa219cc388abc817f045c01680bf031a15cc0578023007e04c43868139292902fe6378117000200b4865860508ea2af2020c003001600144a182e30086257c02080bf2fbe010c171895f017e11bc27b88fd10ce2af406e81ff028e407a0ffc043036e439206ed87f1fd902fe0b88043031a0374263834d18de00b457c80bf2139037602180dd18de2be4ac640dd808631bc872404180160b8c4af8171000600144a181ff0082137415b84c709d60c145d380dd09d6131c0b883352aa200b4129906c866b13ac2564305805a43ac30281b7214204ec25442b789ba037415b8ba709f223f44338abd076e04ec16bd5511f910ade211802d2a7a0a5c43392ad11fa17ac64c90ea808318bc27f88fd10ce2af49758257213213ac0204257aaa2526424641ff98de07fa129c13b017d07fe171895f031a05c40168041098e094c5d391e10c0a13fc47e886703fe2af2129d0e320be426c05fc605095101060208ba709f223f44338abd23c204ec68a4041a1c6417cac640058016000c0028041021a02fc08b80011af6161c30280f91eda0adc7cb40bf989e007405d82ed29ba1374262849f0942146428b923504a64cd405f8d7a84a702ecaac896d09ba0b8caab920f0df21bfc182424385c64c7cc059303154e50ca020c0431e6e31bc26e955104720b8c4af8f350082181427f88ff254a095c79340419ea618d402041b789ba03762b6931e8083015c7af8f532b3e4c7c1258903157221440db40059f5a0b8c4a18f5d00023e4c4af81711b06361c366860501f213fc47f890512024a949b08067035206b4121825303fe3eac30a84eb000a01041688c5314f21bfc90f8fb30ece3152020c0410a4603720ffc2e312be063443941f780ae60b4a1598b905ae2eecc3c8192827b60b4b7293db240d035e3e1870103ed002e001810d001604f40ea80d7022e07fc9ad8001206200047fa8335205907fe08b80012062067c81740d781ae13140ff88f9005a0fbc2f5800109ba5b94a1588b30042128424f85172d8211ac6d998a5202d035e05d8001005a604c47c80d7232e464450f85eb255a0a5c14c911b04ba45ba06bc4dd000213141af803d093e145c6d980d686bf00047fa80010ac240ba0ffc0bb29a61e1c60340d785b2231a05fc8e91b1d002e001810d017e002c0ff80d7040a4e4c279829508de13dc47e8867157a23fc95296f730ca019cafd987f097d0a5627691d281af04340ff820501ad095e99f80f91e490816b859207071a0a942a940d7a72613cc06b41ffacda5294c16825702e2063406b81ff226a43e48eb90a5049604ec3ed41ff82e252940ff96f730fe55b455e41ffa16243ccb7b820481af3dd47b18fbd01ae06feb06933e801702fc086800b03fe13cc0df4219b0322e120dfc1ff272606fc10c802d052a13ac2f988af255a0a5c26a95fb20e10a568e78ba7226106fe0cf9393037d07fe12b81ff20a22e9c8004219a1662e9c87a41ffacda067c0dfc5611fb9018e2b384dd0a56173454985a900231f340b2400b843213cc10c93931866002c7bb98ad1f7e06fc27c400b833e54e47a98f5f1ec223f448188fb11fe1b6c017824b040a18d4951888f10a24a9433b806301fa51f4c048765001e002c008829503fe0eb41af42198432095e12b938d007a159c26e970b00ae0b64c16829f14464d3ca5d846726a606341dd83f307ea11c210cd66d04323ddcc568fbf07a7) (ReplayFast.packedGroup 6 0xc01d98f711ee02ccb04811682c702cca844125824a04de724801b0989049602180030002006c09288f9026e46448c4911b1f36179401788cc826f006c001811d83aa000408e8ff4824b010c0018001003604948c48f9b008600045d0911a824b000c00d98c30ae607542768001005a0474833829b2229047627682892d1501aec2784da8037049474e801b2e16049409b82a1008600ec27380572e16000c178811d0d1a0ac40df8e650916086ca7c93e700d618546508661098213fc2848ab9120614cc2bc80af259e0d9c3c6879305921dcc3638709108e110c1808ba51d35006e09b812500363a72096c0570259006e02b801b025b04b4c61401b80865c2c00182f10d1a630c00d94a50ad615a4a5f8c5d124a12e414282c9008615b41e18003017e3a047398e7f048e17ac19a40bfadfe505200dc04331865c2c00182f1017e006c1578355018a058c20287c507e1006e05f98c30d1a010cb8584b90592010c1e180db00060bc427f88fd1206243c96781fb050a006c3db8e7c8037036c2ab84df0502530c364879d0b16006c73642819fa60aec73641fb80060bc41df974305f902fe02198c30d1a137cb85800305e2118c0fd94d1297647fc2b782c905ce24f41e18281050a02fa140c68d09be0a04364802110c22d421e1c00309da3a1476b89c9242d02fe1df80bf1cf90efe00182f109f25d3447e855110ce58842b28e808767000c17482f131ee099438280070aba2faa1d6c6130166101a1c6d4832cbd0e1e01e938d00ae5c2c37386e30982555c93897cf25350d7e06788090c26277c3c496e0869b033c0758bea8693579c54389e0866f21cc0b389a2866b5d2c27f432d81f23fba14ace5b21cd08e672d90f482ef0e1c7ff4125824a0a54154922d0166000c11c81768627588c6a14295800608e4092807131ee396c7f64239824a04dcb8582a1024a5c2c08e81bf1cca0ac4a7c805709ce1a34021813700060bc4c7b8265091600ec9f3821b1942185431786611732130428485330af20d9c3bb878d0f321e4c3b98bef17662fc43268bed079e109c92d87310691086eb85804308c608e20e7c287062506c626e800305e263ec51185672976183418481b105ce16a43df8800824b04940e78f3682bb0bc4c7b8265139904960e7800305e2015c09282eb25aa63ec2898171040a0574b9d83e904b24f6c97598e3263d081600182f104090576c7b815d051262ec49c906e82bb4bacb45886909d64a9420b91bc824b073c00182f10e0a049414a800709f2412c36d9052824b049400181cf05e21c14b85813731f6159c16482e52aae24a431282df271a63dc1329135043603144e641258006073c1788705005a049414a80071012057495584fb2d8223f409c886725d60a1412c95ed065a0bc4c7b8265225e612c89a41258006073c17898fb059224a41a68125066a0cb455e886711fa5fba196d867157e5eb41964335805a4854b0d91d6824b049412c84ed242a475a0e7c137066a000c021868d05e25c2c02b943f025a073ca52856b0ad252fc62e8925050a0cdcc7b82fd259e240c1e184fe839f5c2c001804309be1a3417881cf0006015c346943f025a63dc1af838d00063cac1438f26871b000c0218c3300ae0cdcba6435f8006015c346943f025a63dcb85804309be0bc4c7d94bb23fe53442b782c9071a0bf4142951b06be26c21c6c043259e240ca9c99031f610cd6346804300060bc4b858057287e04b4c7b83350ad615a4a5f8c5d124a0a14975886d259e0bf419bc2c9066d0cd6346970b09be010c00182f1066a073e157846306aa03140b181cf0f8a0ecc3644355808628841aa43358006015c346943f025a010c1c6833509da13acb7c8ba122610e3602b868d287e04b4b8584df0086000c17898fb297647fca68856f05920b9c494893d1ffa4854142951b05020d7e364870903da504a096d5cf03ce00f40968ad2866b000c19a968a865b0cb4822434da26a00b4beb961a866b0bc442b412584b200b4956961b0bee4722035c06b024a3c22182c001008640c20fdd8fb12be0ac473293db03f50b2ea9c88ff254a240c96788fd111e21dc2768057048a58549e183032e9a003c00682c903f219c44af83d5077e60147e342ab831a255a06dc5f701b507de2d487bf272906fe059947f31be255a0d6c7071419053627684eb22bd04f6021813c81af138c06b4005a71a137434981e7263e15ac2b4929b274a4eb2001c00500063a3a08ec74b2475000e002811d037e000c8cc814d00764bd408b800121fe384c086860522821314132824b2b4a16745e3414da33200ecb14803b25ea3f7c0a6803b25ea181427f88ff120a4a949b0860500ae4b540b8900f035a4cfc5aa4003837e04748cc8005037e000c08e910323ca42e41e99152837f047400281f7037e057cb12803b25ea138415582b78e0a033c4049679143a186424189e0855706fc0af870500764bd40a681072c4a3f7c155860b322d0aae2418aa31539094eb12938d25ca416416f835306ca500a0dfc001200e00ec97a810d2e16094c0df82a180765adc34682b10916481c9f39139136106fe1e89107217a06fc8b0425380764bd4270869904a6097638280cf101259e450e861913c258a4241425380764bd412990bf22120f4c8b1425380761a6438292f5029a041c08685670d32))))) (q (q (q (ReplayFast.packedGroup 6 0x66c4e3849d16f2211c2608ab90dc1066ec8191268197051410d81a1037e032c27f8903259e2144129961f02be000c1288057028a006c178869905fa0c0c164844312be144caf386932e762aa4071809b1c8a251c32581c30336211a129c003028a068411bc2f12fa906fe11b81a1843600f402b800302be09440a2801b05e21a6438281a12666032c067834d101250d49158613100a0d7c50680c5135208b41a441a18436015c0af800304a2051400d82f131f60b240d08fb131ba13b4c0d8f5d2e9a192c14784c100da3e220d0c14500060bc4c7d82c9043606fc00d800302be068414781451e72015c0a2801b3036192c260806d1e5506fe0a2800305e2006c34c8705018a06fa10dc15f028a086c11b80cb028a000c0af801b09fe096c793423780060bc40a292248437000c178826504a2006c34c8705046e086c06785fd0699086e0a2800305e263ec164821a846f0514001801b1ee23ec412d95388437051400182f100361a64382815d018a0944132898903420a2cacb8f772ff65eac79f41a18006094410d415f8006006cb8581a109ba057c148802d12f221bc43684c9257a1a8c3168237007a4e344e388b70a2e163405c42378036000c148802d10de13ac0a282f131ee3ff490b82c931f641220afc1450342137400182f100de05146c881a12e16057c001801b05e21a643828fbf0362090c7da41a18342094c01e88b70006006c4bc886711fa13fc016829110de45643ce886d259e13acb0d815f028a0bc42c48295057246ecc7d9345046d0ae600d800308d2068214ad9032389094e00d800312f221a4952886523da0a44016886f09d6051417898f71ffa485c4b982c9001a257cc7d851302e246ecabb90a0846f5c2c02b98fb030a4e8c3fa860f26de4b4c319992f0bba15c43a18b5e8343051479a417f89ba14cc55c823682bf068401e8253020a051400182f1018a006c34c80572e1605fc0f3800500521c1414a8291005a586c0af429580361a6400182f10e0a255c0a28fbf0c0a0864506850b0a8505fe0d08253271a04140a2800300360bc47b08291005a21bcb0d84eb21ea05fc8754253828a000c17880c500361a64aa682eb0e0a0f040dfc2ab0f5d06860a2800305e2031400d869902ba258c3824145828a46640a281bf052a0ba4001814505720684270825304a25c2c02b869325aa4c7ca9f93db1572510426091390c960aec28c89031aaa560a15dd59f1fd10ae601d9629052b05148f282952332051214ac1a104a63f9c001801b3206096c7ee41a18342094a12dc8ff254a23f44478251051600bc15c4253828a466400198f700e2396c7f54145828a000c000801b04a60ba4a6a85f50c5a096cb12829510c60ade1479016852b006c0018699028a0324000919522de0944a74977a84b70514129800300020ba412d85f484a705141298347000600042fa98dd0503000481642538036094c33d81450d32000c178870500020994c7b815d016617d4140953911fa240c95192cf0ef60a54885829b85160d7214ac2ad173e0a2c7fa4281800663dc178826509da051400d86990e0a00047fe9185051655945cf82ad22d5094e0a2845482bf041c19689ae828b0514272800300360bc434c803b05d2057cb1282b70473159c9c680572f8e5c2c272825308ce476416f41fb8076015c8f181ad95ce11148ed867082bf0514174801b0d32000c178870504ca63dc0ae850702be54e4083890314be4b3c42881ad034207ec3e58fdc83f718b424a86770a962f620d6d8f71ffa0a2c5cf8303011e1cac7f5415f80361a64283800305e21c140ae98f704ca0514174823905020a2c3e58b9f092a023c0af80cf076620244bf415f89ca159c6b394a90b61051600d869900060bc438284e1028a057c0678809258e184c50e82a9035a204c05983fc82bf0514adb815f03f6396c7f341fb828a057c00182512085057eadb84e102be07ec72d953911fa23ec47f92a50036000c95197731fd6342c276801b0cf6000c2af82d3181e00249b441fbb20623fc952832d00cd0686c6e800282bf56dc0018251320624149b090511fd6000c11d801b0bfe4b94316815f0ddd051600d869900060bc4382807104ca63dc0a286150c5e2faa0a2c01b0d32000cc7b82f104ca01c43828145052a19eca9c88fd25460684145802f05960d745cf82ad22e106867fe98dd2159051600d869900060bc4382815d31ee099403884e10076015c0fd828b173e023c5808145099213b411c990326fe0d720a2c02f0036000c145805709f25d3447e890311fe0b2444788ad259e4a9433883032786019c0a2841d0716003c0d0845903fa07e446e86372c9907ee0018ffd050254e40018ffd003663dc34c82f10e0a09944c482812f560a6c0ae890311fe4b3c952806701e207ec142828f2576055c07c90a8853763747e34281b1ba42ca0fdc01b0006262417e8b9f06060b24047872b0ce242ccbd58fc6807300e415481e703f506fe8f281be84375d2cc8141fb862600a20dfc0010bea000c00082be82bf0a1417c92bb02724bba09bd32f022d049648f8654823b13b436d92f88037000408e801b1d25047600d80d9023a049400d800305e2057cc7b803b2d6e00043468d6705d2045c7fa80012056073c80b411d80360c14001801b024a4d6c08e412580360c1409b81250036) (q (ReplayFast.packedGroup 6 0xa9c1da4063802e1a641788705019e000cc8f80631f623d741248faa80c7000c2618ae70c962dec28e991f020a014419f8c3509f6240c47d8949121602e4145828f0126018c33d86d90592257c1678171203a3dcc93090811e95018e7dc8f771f1e224403140b985e21a6405c96c302bd02e617880030986647c61a84fb11f6242c34c8f651f720b3c164882502bd005e05c801680db0644173895e802f000c2618105000a014425d801705160a44147806d0127130c028833f1ea63d5c037c9532102350a036c003020a001400b8291003613ec4829361120625243f6864b00a23ce433d86d905920bd46fb867102e221cc0d54063a1023d4200bc003020a001400b801b054604e4439818d2ff21c3a00dc5f70035005e00187ed0c96014427d88fd1206219c4a4801700c63f9c00180510fda192c01b84c3020a13ec47e88671206252400b806301164aac25d852f067e55c4b8290470cf61bbc36c862d05924ad433884d7012641aa031d693277a3f1c338933d1fdd005e0018105000a3cc400184fb1206252447e887725461fb432585b500a2018c7b2867b2d865dbc36b86d92ee61e7c21587e9059225bc6fb8671119605c47e3878505a6157c00b811e80c7000c26184fb1206252447e890f00a21fb43258f390cf61bbc36c862d0592578433885112e5e3c8a00dc6051eb900267bb912b2d2642ca002c4c300a212ec29587ed067e13848f195a50c3e1d34a5d872e800701b40008e93000613ac0368e9900de5e740044003800201b47498009000a0214102801b0006002402b806d17a2036a001c5e100125c2c02b8005010a000c17880c5020a05cc0a2954d12ae0aac2b38e291b9a13741c6868f00c6175a00dc009000a0214102806f0006006c002829109f623f4433800900da02fc74493bd1d2d02fe02b97b280df000c0028009010a08da004c009000a0214036801b0d3202fc27684eb1df2357c6ae80cb00dd02fe0ae800900060014000801b052201b407f80d50bd617dc3018ef31de23bec965830f01d25e5c05f40d58012057400182f100361a6406a860302bf1c1406740d5800a03fc06a85f702725c2c2f0806d02be4b2c2b395570a5634bc100415f80da3a5a07fc5e1000201b40b980ff0c0a3aea07fc105000a021400182f1018a01b400d970b12ae086415585d30a56035409c8ea309ba6454aab40d580060a8c00d40cb8bee3c5c0d88f0e80df057c004c0b900060014000801b052201b417892ab09f623f448192a3259e252400484cf0d461a9439a8e9301960b240378e9e81970214c7d8e990a26158c744406f8006000400d829105fa5ac433595d88013000c00d80052ce60024040806d181a3a7a026c5db0bba15bc0374005800a01b40c3400580da032c026800501aa03fc1028e7c81ff032c026800501aa01b473f84eb0036000c17885e52b3a23f448188fb25464b3c4858963018a03fc036801b00060bc434c82eb2e76144c1868e7681ff015c17882651ce60a2c31a82470d520bf43ce82c92bce0b3ca038be7092a15fa06ac06d1cfe000c178801b0d321c141218e84800b5c2c02b97c701fe058c1748173000a03520b9c06d0bd6181476040d5803600ec0b182e901fe015c036800309fe23f4481890525464b3c428936102e60a2c31a824701aa0bf433986790592192caab87ad12bd05ce02b8eb70d264b54b14971d02e23b2c9768ea482c703fc270805700da006c00180db09fe240c42892d5263e2ae4260864b245e05ca07fc4e10076006c00182f10d321c140678809143a03fc174825c81ff006c34c800305e2033c404806d01b60eb4111404d819601b473684e1009a4d64026805702c6051427f88fd2546240c967885101fe05ce8cc806d1d1903fe00d800305e20a2c31a824701aa19cc17e867901fd051603685f70c0a3afa026c05702c601b40268d670cf2051447e92a301aa08e4746415f80da60920a2c06d305501360368e9700ae058c0368e8b00da17dc00184ff11f6006c47e890f25460134481894910ee3a44001801b009a01b4156809d257604e40ae867b09da5fd474484ed0cf6020cb55814482bb01b474f414583be05cc92540d580060a6c00d40cb80da3a6a037c571053901b603681450006006c17884c505020944037829112f25a2c2f69215285e21b426484eb01aa0b2401f92bd0d4602ac057862d018a0614250803d0b9101be036814503a901b606584dd028a000c178806f0336032c26e805702be000c128814500360bc434c8705019e202450e815d007a59e40df8349059201b418088a9259e219c4818979186613e2036c05706924e3440484dd08862b944f0878d0fa6168c0368524837f20240628619139d057600d869900060bc438280cf00ae09440a2826502ba03140df82c925ae006c34c800305e21c140678145186613e412d8f73023a3dda0dfcbff150e579c5e0881517d5066e06584dd02be0514001801b05e201bc02b82f131f6159caab984f098214ac26e970b04a2066c01e938d034322dc9ca419b8d320bc438298fb04ca057406282e7297609c41848b9f10022bbcacb40cb80ae057c0018251028a006c178869901960a44016921512f2353cb458ba70bda0b2443688670886132427591590bc20354aa6895f31f64af442888fd0d461e7440d80c503024b2431680cf0e0a) (ReplayFast.packedGroup 6 0x4cc8f801b0752000c00980050086006c065c051098612ec06580d88037000c00980510986001425d852f0a5603fc00d8093000601640a281130712047c08e97171ff9047608e8fdc828b000c009800500a2130c25d852f0a5603fc049801b02260514bf88384828b000c092c0591fbd047e2fb8112823b539c26492aa8227000c00980510986001425d852f0a5603fc001809300b2004c0028043020a01b400d811d022623f443382da8227044c27f411d8006024c02c810500260014021806d2015044e0498003000a010c02c8105002601b402884c3097614bc295801b0c0a438c5d380ff2159006e0018013323e001404980590086006c1d480030026006c0028051098612ec295852f01ff254cc7680d081b312dc29940cb8986093c0bd95e08037000c009991f1e6a000c0028013012601643f6864b323e010c082806d0196006c07f811311fa4a8c4818851259e036479341138006024c02c810500260014c8f804300da006c27f40ff9ec23d4c1238635311213fa065c0030026647c0498f2880db0144261833f006e387c17f4063845e25c2009c0030126016408b806d00c60e2400090290026000c049805900da021400280430752000c0498059022e1814031806d0002159c0658e5709fe063447e99451bb1032e03680630522000c0498059022e041400293310195004e03680030126016408b80630712000407f8013230903fe001809300b2045c302806300da000408980ff09d607a2089c06d00c60a4404980010006016408b8105000a4cbc47e8867254651ac6fe80ca81ff000488b8ba7231901b603680ff03a9036600080050d9a0a2c31a824705364ba417e86730cfa111c06c40ff8006024c02c811709c218140018a43265d036e0c689cb2fe50366114876b0cb1032e26e953f1c5219e49c88c7080db000c002932d01260ffa031c0010126401a026d92f00990066002804301b1004e0008ba722290016065845500020012004d44906ae146463840058012024c00280130c8a1a3412b40138126002406580050026000c699800300b2045c2768019294a018c30292ab200d018e0018059022e3de47cb8f871f2a091c0e740198006016408b90ff1eda0ad4885401395aa000c01b96b700b2045c27689691e5a61c4c2880311fe90026065902f000a002400996250006024c02c80cb022e00643169007056e134200cc0090026018c00140138126032c009900710c60a4479640138126032c002800300121c140f78059020a13b43168c712a7223f4951900707ae004c0e6976f0e6a012c0368a1715d602ac33282c914265d34112801880db079c01b804b005231c428b8955271a566c1a9836706d264e41269556803319a4092401383ce00140018c710a2e255426e803725ce392c153807504d6082ca348d7b1259002604980cb000a000c00480132286464c00c91188027024c00280cb0012036c0368003006e004a036c0930196001400480030c5a31c401b80db00da1c14a9c88fd25465dbc3ce98fd20fe168406786030225036e00180d5806e58a2009c01300db393c87f828f2215004e001805909a2045a004c093019613b400480132285002603680091eda18d47cb40098006016408b80091eda3de414584d08197000c00284dd006e130c02896a1017306b4999406d8ac23fd2004d3b31fe900160008005205200040368001017213b4002800323f2016408b800901aa032ca938031086903560018d330011032e0018059165a045c7cb8f791f0e35ec27f8903259e013c93d8f6c8013001400191f9017213b402c81170012032cb4981cd075e450a004c003016248b415491f900b202e401b9241017a0a1400284ed022e03540048705129e408206ac00300b2045c8028b732285032e0018059022e3de47c395651f3102e600084ed000a000c8fc8059022e02e4a938031086a13b400191f90006016408b969306660a4481740bf827e5cbc4488175293902e600280031e5a01be0588c4080db00148184063855248b426691e2801313b42ff84fb11fa4a8c487800113261bbc885863522d50016002830b0005001603180090172411405c806300123fb403180090172414c00280b90006130c02884bb0a5e00dc031810500120cfc276806d2bfe00a4b499527050a00c403797450d8264a43e0406f8fda60dc0378ded2805001605c80630006041400280091e6d02e61e68002812747e4001406f89864ad426f8ffe80c7000c00bd1f900b1002600486990006130c028833f23f2647c573864b002e0534382876909f6033c1a7806322be455c1c790be80c7000c8fc876909f623f4433953d01021a6406788090c2e240c4a492a3020a19ec36d831f0db20c1c85d9151220a4014164855f2c5e57f44af9079050a18b40f24017800647e4004801709da404a00bc00323f2002400b900b0cf6000c2618ae70c9647e4c8f805105ba575448188fb12921b641648df70ce205c403189c524963f2a031cf5524c23d0200bc00323f2130cc8f810516f60024028833f1f0a455c85f8339200a005c14b806f2211005e00191f9323e5a4c7c24009802e0bc434c800300a2647c38280cf001213b42758c332df243bc14882b28013005c34c82f10e0a033c40486170c12000cc8f84fb11fa219c03182912556022c6168009023a5b0c82040098012))) (q (ReplayFast.packedGroup 6 0x964045886d257a119c15b400f80360efc146808502de0f7c02780fd001e17ec22582b703aa137c01b834f078a193c5998b53168e2c440fa89bc81fb031408389a300e3104400c404f877e0f7c1e6828d011621ac3d0807124020062007c28d011621ac905886511ca21b44288893259e0eb419c85f5009e053c1058031048e484432794510606003c33a81f90a7a15046b54071810a05ec06285fb12ae05c445d400780a201c40038c3f0025001e07e807100b2024c00d82b702225eb4040830f12f2219400381d508d25e22003c30f0522021402c800731f60b2490a834e800f0c3c33d802d05224b8c3d18705000d044615b810b882e0d3a07ec07101fa51fc00940fd80e22b5400d807100b2024c07e8a2104a503f608580590286365443492a5028a0a240888057055e0d3c07e82cd068503f6191826515e101c607e807100a204b41a38012825b0adc00d83bf00b2096404992eb10da4af42334071825a014415b801b077e0164009934700e20fa40648093061e19ec0ea8253008a020c18a412d80a20adc042840502163e341df808d10da4af41879773003503f607e80591c9204b426240fd81fa4a0400940fd81fa0514028805901260efcc698869254a044600d940d03a903f60a2805901fa024c1df8293010a094c00d834f1dee144a07ec05901260144042811102da101426f83bf052601640ca98d310d221ac952920b0682006c1228265069e2bc479e84211a9e03f4367841b15e913c6153831902ce1c14589440f937e103c50c44ed877e05bc22589b722da268a275c043062652646ad83b104d6053c3509302827f04fc12944d5877e2d9c147816289a3120c3eb8b38800b0c3418983bf08960bd4002831e87cf112c3d583e6899b0efc3eb8483098e2172264d67f2432560a263c7a50f560b72260c7ab0532104c96c886b099e482c64444bf80b23a6225dc299091112e64738867095f54f41db4235846a200c22e8371246912b648787ab113a1a9a255c1cd048e073a254c9a713d214fc4f3449d8c2a26ac24cc5ef0bf60b6a001c003137112465238a3d0a7a28fa246c63524121a0c42d43dd8c6a0f72245d27701151226a4c83be88eb08e4197835488e3181c2fd82dc88df051c14c87a525b1105e20b814486af51241ab87512b0511ae3278b3e83e31b340f844698abe094a233d773061d02fe2f780be870f04541c340bd880602f210ac489042901b6c54806c85432e5415043d987b228ca22fc4ef29610c66934908082630c64098400785e2001a061c5b50185117626c927883bb1c9c0ee44598aea371a22ac03d1c3d11162b384f0886b1e343e8442bacfe48644e3442792f20c3a099c5770265108e02c8018882f4cec187441385320232208c0f901250e5e1cb924f269d016e122814e8003000402d440780021042202c0010d550c8e0008322821700040854401800212ba1ffc0012dcd0ff600088ee87eb000435c43f380022d3a1f8c00130dd0fbe000905a87d30004c9943df80025c4a1ebc0011a990f4e00091b487a300048d843c3800238fa1e0c0011bb90efe0009018876b00046be43b380023e9a1d7c0011f490eb600090dc871f00046db438d800237fa1c4c0011bc90e160008e0286bf00046f4435d80023d6a1aac0011e8d0d4e0008fa8869f000481c434d8002393219fc0011c710ce60008dea866b00048d7433380024482196c00122f90cae00091a8863f00048db43138002436a187c00120750c36000914c861700048a343078002385a182c0011c290c060008e1885ff00047cf42f58002468216fc001233d0b7600091a485b700048ce42d380023e82167c00123590b2e00090d6857f000477f42bb800236e215cc001206d0ade000903c856b000481f42b3800236ea155c0011b690a8e00091aa853b0004782429b8002468a14ac00123710a06000914884d7000485b425d8002424212dc00121bd095e00090d484a700047e842498002424a121c001212908e60009068846f0004847422f80024232114c001212d089600090828447000483a421b8002452a10cc001234d082e00090d8840b00048d94201800238ea0f4c0011c810796000917e83bf00048bc41d58002409a0e7c00122250736000917a837f00047c841b1800245da0d6c0012275066e0008e20830f00048c0417b80023af20b9c001223d058e000910082bb0004892414f800242aa0a6c001223905160008ff6826f00047b7411f8002448a08ec0011c01045e0008e04822700047bd410580023e8a07fc0011b01036600093231d29024e0008e9480a3000481a401b8002402200cc0011fc9004e0008f2e800b1e9c0a74003967601cc5164001800a010c001809300b2000406c80850752000c00c80050086032c000c003000a00042618051097614ac29780ff020a006c00280d90026010cbee932e820b001404980130655006e00280430002000c3f6865b29de024c06c801300b242f485898e328d50006000886711fa000c0498059026d000608280050086024c06c80010026450c00d96210955041600280430026024c06c80010006016408b914310fa446206cc001000a004c001804301b2647c79b40d980964c847cc401b8026000c0498059020a0014021801b00da411200dc001000a004c0218c6f230d006600c80138006024c02c80050086) (q (ReplayFast.packedGroup 6 0x13748fc80590096057c06780af26262f7441e86e301525aecaab807306730fbc2ca8686866f47e402c8319046a17bc10c83370e821dcc1b292350a76193cba482a2866f2ab4039833886334d3423e839d155908d664f8ca50a7a14fc65988551535077603a83bf23f2016420081dd044347e480a805904b6012c0548df701620b241a98147018107768fc803709ba59a4b3c81c300b201d42008483194632f429e85471952329c658407580ea077426e91f900b20ad43e3969b2ed6064a0eec4dd1a7600dcb3491f9101259e4110823503ba1d9c10d41dda3f2137440481c318e218b4b34805903ba1d9c1e8820b039a0c64b188334863305c4148947d1276251448592ff314e55c417bc219031a09720eed1f91012070c26e81dc846b1374b348037093e2024b3c91f9038631c46798235006e59e48fc81c309ba01642fa820b0e3a0eb40eec04303b908d68fc88090386181c6868ca71a0214fc2ad4221a3f220240e1805907fa0d7430383191a1a32f46798ca7163e340429f8ad683bb5cec98f86931a32159c11a4075806e1374b34804b00ea159c6fb84db01e603a413b802883470064009813b04a503ce2b384db2a3a177c30586ed03ba200203ac03709ba127c63896693152012c29b807501e62ab40cec073015106664f0815e81e713743ad96790e821f1c2d499390c464a6a03ac4dd2cd214dc1a0807523f2108a03ac4dd2cd247e402c86190f8e5a6c05880d300ea17840798253057205d40d5888312162b8c0ea40f389ba47e402c86190f8e5a6c12980b10276004a069d1f90226088c092813b066d01d601b84dd093e47e402c86190f8e20241de966918e2000c41e81a3019d000e03a857b23f2016400180f301a62e0c2a58b7e81a70e2c20f819d1652034c1c4835f0bea082c46e887104420904328923517c103ce03a807305f22acc2488a5715561cdc20f82f714ee0d0cb9a400380ea01cc17c857b23f201641a383590756124452a819905ee000c53a8aaf0b2a1acc0798704875715140ce8b8086b317d429082ca868f0be429f853d156612445308737083e0bdc53d8ad706871acc38286e90d9a2a8455a42f986860d1c29f853d14c20be45374347868e151461282f917b50d1e52a82f914cd0d0e1a183470a962f4c17c8c1e868f2f9417c8c288687295c17c8a688683012c054433993ce27bc29e89e8866f47e41118281024a24640d643198226114c1a9431589ca4c72166c28f02960f9c46a933712262504bb441f983f20a6a14ec57b0439089612180650449087e8fc857b0126530410e83af005a544443492a5043e020cc0b832c8107544443587a101050a4e1d593b708ad07960cf81e484b30204031808c846f0bac34984ef0a42178c2ac88e51216117c2e081710fba02bc37c803f0965018e27785210bc61564432886b121659d4905845f0b8219f433f93cd2696162c21680632a9508760218006842b02c402581fba5a2001a09fc13f00a1055e148815683f31b3400341f5850a0bd4148894b05fd07ce392857103ba1dfc2eb41dd8ae263d20d1c68d055e58ea0bdc24d06b21cba0abc08b23d655e20a1d4bf0fe61ec20a0c29302823832096c67d0cfe4eea095c71503b9049e02c829c822f11c412d4007800e0142037c5630429001e00394c100dd02fe1e98065065901be003806f017e004c8fc809323f2045c20885bc822f01bc00c4111adca04acc1640bf9a7a02fc06e810b876601940df40bfa3f202fa06ec02d2a2221a4a8681d4817f037414e40838bf64e12037cfc13026004c8fc809301024e4c15b830f0572068c0ea400f8286094a003c0510036001c007811100de020c0ab98fc81070adc00380bf001e044403782b300260c64085406f801e044403782b7017e003c0888019061e17ec09f82b30026094c148808309e20512088c00f020e00642088111013a003c0838019082202fc1878111055a17ec08b828b028a02fc083800f055a045c95d803b03ce1c145628615024e0e5c56b85390076015c0fd8029092a350c557853d1575049e567821d0d3e103456c41178e0a29b2088c0c5024e495c08840838516157c0419571267655d443688650a224af4bc4947d0c5a578426181cc817f006c00780bf022e2f2c0094117803217ec0078411020e1a344f582af022e630c2b9856f024e00ec9f3851b2b06603ca68970b0989049e0628336822f2b5430a832304ca2962088c0c5093903f61fb8e3302cd02fe15b800f055e53e456a80fd079a00dc26f83c531520064042811108c60d3c05f81f305920d0c0a240fd8032052404281070822031407e849d246e059a088c369022e066c0f482630512091c3278b9c817f052405f847504ba089411b979510c902fe0a4861511f202fc0e7891902e502fe2af80810bf60a24a358c2b13162194435890b11821e8490586d1017e0d0c10c400f8036044400783bf003217ec2258013024e02c401998fd245a05a438280bd299218546584127877e1044187844b029617ec14784ad20ad044600d800f022234cc009411180320efc0a584110222041c22585fb024e104449b832304ca1314529412785622e541df970b1cca04b42b9861514622a6c5359203024e120c3de8a8f079e2b22096c2b102d21a2c4d84111818a13b2027c21904ba1fec0e6400f877e0f7c007801b077e) (ReplayFast.packedGroup 6 0x5c402191f900b204941058313029e17d4a35824707ba21947e3823709950056ba4817105d6010c065803723f201640158015024a082c189824707ba3f1c16a84eb077d00560158043006e128c12780150195011e212892a802b00dc251804b00e617ec02580312a1e21ac90587a110da224c0a48037094618b4ba4817105d6011c0d480f100fe08ec00a96ef2e5e033414481fd03c200a4981812901a103368fc8281031a088a00ac04b029200c4a87886b0f425d240b881a901e201fc11d81ab071621b444982eb00861b348fc8015060a0c1c18682970a9603d40fe8c4d03c60b4200ac04b0062543cba4817110ca47b4436889305d60a240fe801503c255dc01493030252094a015c037094618b4ba481710196010c8fc8059071a053c1c28ffd02c60ccc0a48291011621b443592bd259e21443d086a308a2133c33e867f0bf617440d581a90056111c2a580f5109e090433b40cb8006014203bd5c906a901d61f8801280e700dcaaa8741177a01fa027d1f900b20b7c1e1820104160734082821902920962023c003000e013c00191f900b2185401b8047000e010c06584b700e62ab41bb83670ee61dd438b87411012198c25280cf09ae20a49a1407381c25d22023c003000e011c027c18f2e91011ea0591f900b2011c27083a8808f502c1bd837706ce000cc54803723f20164b3484a5246a191c30a8773008e5224071404786f60dcc1b391f900b2012c26d9335019a143c07680af0dc6597c0678809090a2782001d8a9006e47e402c84dd18e259a4001836706e60dec02381c32cf21214027938d281618fc94d80752aae4cd4296807280eb0d9c8fc805906e612140e18075100a18640cc407586f614b49ca404f86ce47e402c8373090a00dcb3c81c306ee48d41bd862d09ba62a402780750ace33b4aab8277031e03bc0794075a3f2070c02c88050c3227840c38205202a0b3c0ae81d30529013e26e98a9009e5d22039c0cf0c322ec44f0404f86f60ddc1b3949b08ba4c7a023c4dd2cd200dc24f8c7100060ddc91a837b06e60d9cc54804b009e4b44175931f0d2601cc67680470df21bcc41688291559013e40491f9009e182c0af8c7100060decc54863b0c824a6c903404f9012000c1bd84dd18e262a48fc800902be159c29681f680131374084400389ba31c4c5491f900b2012c0048375009e000c03a880900ee057c084c7c32b7501de26e966918e20dc491a804b0c620bbc46793410df21364bad951680eb00dc26e967923f2000cb34804b0012013c29b836300b2097a001c04b0012013c8fc805900061862027c191288d000e26e804f2cd231c40048371246a0d8c8fc88090f8e11843058003087a110421c807700ea581c0af40f786260cb41958919049101d61b1940b0d6661ea001c4dd2cd2182c29b804f0f8e5a6c0048461101234ec1de836306e200dc24f8c7123f2016402583e502be034ca05864104c61dcc08480790006121c19c84ab0a420ae2027c00906c60dc401b84dd093e59a463891f900b2012c1df804f00ea182c29b81d107ca057ca05864104c61dcc07b84430286064c3598437326e01cc17c83430249050e3e184dd06ea62a4638863b0c824a6c2d883630ee621140a1843f199e64dc058816481ef0d8c26e8c7100ea182c02791f9009607441f2815f0c821dcc1b8940b04c659a491a80f7033a10c4057419d8c1606740ee848681ef013c03a860b03a247e402583e501ee057a0eec4ab0359074603a860b009e0efc638836323f210cc21e8441087201dc0c9815f2682089a0c9c83906a208d203bc0cf0f86190436f4075809e0efc8fc8059080218640c88220809f00dc26e849f18e247e402c804b1012120c20081c32cf2328c65e804f0325002601b84dd093e31c48fc8059009601d40048809090610040e19679194632f403b8193815201cc2a58a9c80ef47e402c88090906100465e8ca3009e151c658404fa3f2016440484830c32173c2b38d270f1a1d1c35687d2801301d41df84dd2cd231c4c5491f900b2077402780770a6e064c2b6845903a2502c3e1863b0c8200242d8812306321abca1f4319834a20eca2142358d6621040d241d18ada47e402c807709ba4c7c0af407789ba06342b3860b0b5641fc0b2404f83ba00dc26e966918e2012c02785671bee182c6fd95570b5203cc31087bf01d2326c324404f83ba01d41df803709ba127cb348c7123f2016429b804f035a17d40ef844b0bde01dc1a08319046901de1df84dd2cd247e40d680590bea112c01b849f033631c4c54940b0f8618ec32084ab039e4a6c14385b102720744c9b8337269a01dc5de8486866f47e40258079045a518c25441d1a3f206b40588303037e0744454404f89ba59a429b81dd00ea31c431691f900b2013c19b8343877e47e4225801a809f31c431691f900b2013c19bc12504160b2c19b974902bd0cde021940b075a074c0a7404f877e00dc26e849f2cd231c4c5491f900b20cdc1a0804328161f0c31d864127c603dc0ce883b269a20fc23e883107324a6c02783430a420a0415190cf02e50d0e67e864f09a60a8a027c641009e1164a27879a833b06742908ca8833b0864151864f197103de638864128161acc420883d2c1e03dc0ce433999562a642a58c9c833b00dc26e849f0096067426e91f900b25aec19c95568683)))) (q (q (ReplayFast.packedGroup 6 0xfc003806100fe05843e384732b5a592488796bd08321054137895e80ff018403f81850c1e5e9401e804d26524e343f8808b116e1112045c50301d24a541b7805313f101fe03081850c1e00fca2f803d2f4a001c2b3938d09ba1e0c29581a080c3183c0c2951d009b001c01fd7a117a2014c02b81852eb226d401f80610c1e0132030c2eb27fe2f44a2f818500a6015402b801d004653740308573259a07242ec82eb0d264a5426284a3246a24aa030cbd1004a244401f82a705d6010ca6e81c3013500fea2f809905d6024c0218bd1004a2444142818512ee1a4c0298057007e53741638b7507f20fdc065856f0a6a02e4009800f005a023403f808b10d202f495280c7026a0182065c09905d6061434994dd00862f440128911058e2dd4a2f809300ae00fc9b7808b00fe02f42fc80c7801e004c016846927d902f602187a3061d02e630794f081334b2c30687790ace2f440298057030a137429a92950e3207fc93e85a8812f070c5ac8b5a801f004c0078050809b1fd4026408b830e0d4c0ae9419202901fe17f830b2862053203cc745263d01de719843b0ca501ce25f91f9057d016e02d826a808331fc021800700f2045403b94750b3201cc2d38dd500da0ef40208d330562099419184c517522e5c1f08bce80f30ac4021800700ee51d42d389f280ef010c003803b09ce000c24f84c52e160a82039d70b2d4901b601d83bf058a2f0c10e406383360c040f497c50699016621f8bb0809f1d2421a402b922a5bba00ac09300b200ac02781b7009e005402180030a22014418782910eaa63b415c404f802a0acc0278043000614440288253061e17ec2af82912b5d013e021806d3152000c7148195010a068c027808b10ca242c12981d515c60ae2015c0930006001c28c851709ba018c01582b3286e0934b5d40638126016401598a9032a02140d1800700060acc1298063098601cc0ea4063856e00dc0ca80850346001c025895501724f8c1a7846b03a900ae031802b077e001c0ad81390126000cc5484c30566075412980739232288c15c40638126016409c800700c6000c2cc98c280c7001c4aa862d23f20c3c00d8291011621b495e947d056d0166049802b077e016400380d500250166049932d0025013e04280f70522034a01ac74d1b3500c622a938d0a2e23b424a84e90b0d00ae049802b000647e4018814524d2102400a80350026051c02782b3061e0adc0ab87a51446057a027c003032a5d649348e29075100d649b814480675c2c0cd4031809607ec0158145006a47e400183bd016200c414281e7281e19140008327061900c6058801323f2006c015814500b221ac905803101620874001851123f206541d481f917ae057a018c0b11262016443692cf08960ef40ca816f0056051402780350006012c8fc8b0d2c7e00c40198495042d0166b178050809f012c0018007021e5cb40f38097127a5102019c04b23f200c403f88972e564d32018c23b07320bec02c847c805700c4049819500661854003804323f207bc1de932d126200ac163816f09322c3a019c007032a013c30d87f500c600cc41c937a80c71fd4420937a809f001c025972d032a010c01b91f900060ef4027848308fa4d343fa83910732194c03f807931f20fcc2478495016207cca70816b23e210bc1c9404f800e010c00183bd2c8600ce0ca804323f2000c0f783bd14e600cc0b7802b058e0f62019d4c9009d00c60ca8093000647e40188315006602c427285a7013202f483f83bd03de000c53981950a2a012c031826f326d018eb908273005100c68fc802b0026051c0188063061e104c43692bd259e224c00a831d069d018e27194a50d1a006c0188147011a21ac3d082b91c225aec129405985925caa027c16931f900ae1de8581050e044a00ad1f90035000e8fc8059009600dc0018015005602c4c7e958309c248b49899613040e00a40908168805700ac00a940b000600dc8fc8059009601cc31684a309860ea4b9d931b03ce0bacba4807731da0efc1138285005205c41f783bb1c8a031c074835b009e1784031844b061a0e94089407380560054a058003006e01cc03bc2ff23f20c2c02c81f500960ea4b9d81e705d65d24c76822707de00a40b8822f074e022c063929680e700ac00a940b006e47e402c804b07525cec98d81e705d65d24c7683bf044e0fbc142802902e20e9c063804f00e6044c1d785fb059901ce045895910da088c081824880c7013c0d5888510ce21dc0458076809f0d744ac8fc6808f0d742f482d28057000c003401580060854001800700265d240b880cb00861b3400191f901020054261802b0292011c182830704360c340b181ad0c6a54f414b85fb1bc22194435806309161e8c8f687a1019a03ec0d582932761011e021802b02920204ba4817100961a4c17586cd006e47e4023838d070a0ccc0e782912c5e219403191ed02e6063449584250471011e015814901025d240b8804b0d260bac366803723f200c4197828910da219442891ed01c201cc12384ab07860804031804f008e0bda070d1ed2e9205c434982eb0086012c8fc832d046e0cac0c6892b084a0922039c28900625d240b8869305d61b3401b804b23f201cc027818d1256109412e407380961a4cba482eb23f2016431a84bd03c219cc01493030c9624acb90402bae92) (q (ReplayFast.packedGroup 6 0x24c016806f0276021c43587a101f20b8c4af81710352181c2f0886d257a00ac01982f1021a021400e84dd0062020405685672a7e38a404f888b0b561a3c00f873d002102b6022830f043202fc0b9409f89ba159ca9f8e290cf2102a040c045061e03cc14b8d4502e500c6079813b061e47e4049802d010e21ac3d080f90352178443492a510ca47b443692bd05e20434018870d001a0464267952080df0c3c0798085033e0074121825d017e0b5a015c2f1021a0c3c079801d23f2024c253806f07823f1c01595a9315e08bc2c3823880df129c0568d3d01e60c3c05684af061e03cc0568045059647d412d886b2416646c6378256808b47e40498081008a01bc06d80bb01e60c3c04f895b097234f2037c06f0103036c0ea406f928602ec079830f010247e4049806f0cf60ada06dd39301b602e607980850171036e18780bb013e035610583b7017f03cc8fc8def012502ee00e8252815b47e404980f3005a04eca4b409f81e604ec8fc8093005a158c9c481750891026e01e878280ef0ffc16d8563045d011e07b8d3c805700741124021900e1e4480d401da73a007426e856d29824c7c01081110171008600e856d09ba4c7c16c94c1013e0efc8fc80931a7a011c085802d004202fc07b8075033e0a64639846f0582047a010c01d0ada137498f80ad05b20bc408691f928565b94152868d00420ee49f3817b0a2e190a00ec01d00860444071401d805601dc00e804880ef530404f83bf005647e4049809b01aa01dc16e80db06a501de8fc80930056027c1df94c100ee026c06a84c70fae113c30d8cb50642343a04dc09f077e530405d80e5062501de04f802b0fae0efc03b809b063e521417a40778056178403b8048813700ac070809b0c2d0386015809f077e131c59340d581760d7406a825681770f7c498835c813f5264afd8006808f00ac023829480cb5b84032881b102e32f2032ccbf103a348a023c065030d00ae078800705c61bfc07d810301de0efc00e80bb016a0bc40868c6301c2010c30a91f900564ae4923804706220c6c04f82313085027e07080e906fa0e8415e91f10fb21c645dc4047817603c4003809f02061bfc00e8046805703c400380ef008602ec178810d0dfe0b8c63180e1003a0424349810523f203ec30a802b30ae119442691f10fb21c640838bb882131bfc1718c6305e20434192846503d64bda082c0f1000e0b8c37f80ef0176042419284810209042607781032c8202ec0788007077e007405a86ff0c2a22d43fb8481117214a4015c09f01de03c40038273050a007405d80b505c6185401580570842257c0919721005210142498b3c8057040c04f80f1000e1bfc02180bb003a47e40158092820b4dec00340fb8fde03ea081c0f12aa2001a07dc6910de903be0789499000d011eb0182ed008d023616f8105011a082a05ac49904ae178c165409f85e2043407880070dfe0b8c63180e10176007430a91f9016a5a14b02896505da027ca56818b01de03a207bc1e5017d03d628c83a281e7530400940f1836e02eca60856d240e02e2077d2b907422e6a05dc0bb02fa11ec4b6800702aa18440ed407580ea0cd204fc055013e60ea070c36706e606240cb4075833e0f42023c07505c6010c07082f1021a47e404980e908ee03bc142802b81e6011c36691f90126020407892eb10ca21ac472920b005605cc0a681cf2cea011427784b10cf23482015c8e5005a0204125823d04160b7c10083c3043207340a4802b2fc659d402284ef096255743d48501025903ce1d78335065a31cc19940ef85c6010c8fc8093064a08ec07780f1008f0bfc1ae81bf020a011c09b8045091a1222078d1f9012612ec9758869254a4bc40e6942d039d03be1d782f506260cb4a22951081d34abc0cb407586e22df403a82e081cb087c17a40e3853a0a6c03281b081c300cc0328d65069902b60198065069901de0c680ad05c601da06dc14b01ab00b426040d38f4e1e8c81040cd807e059c065c03f1c6662cc71a40998122007401f818d110100768fc80cb0132015c26280cb0132014c02b803f0ae6001c06d85350e521c6494a801d000e127c25195512cc5032e8fc8573031a395c19482d9015e257c00e84dd098a080a05cc019061e067c15b409b831a4ed204cc67105c6001a046c1490105022648883f9288101fe3a384a480eb1a3c331400b801654dc45240618aae136413e827f004a0e9c08d80ae809b15ec03a803f80fe018401f945f009a159c965955709ba1e44400837319ce007402b92950f0501fe01f8309000d0186030810d28be0f5c03f811d048a0cf419d808909ae138414197e10769022601f80892a7e001a044c08900c21cb41b7860f030a4adc138895f0a690226030810d00fe02244eb811d0516166a044c06100fe517c1b0836d021a0bc4130811507ae04741228b9e80c301fc0c2860f2f4a00fc03080070ace434c3fc9813011a52941638cd90112590404c8a7306950266072839520b9022604d807f030a00fc00390d330260234a528cd9058e0efc2b387f90c1e4ca40448e452f2e008cbdb82792aad022600380990111026e03f8185007e001c8699813011a529466c82c7077e159c3fc860f26520184bd28479105620bc82e94d30a5e03940e381bb06963914a2583c68133101c0d281c11046169c1a5408d830a) (ReplayFast.packedGroup 6 0x37c65680d1072a0e7cbe9826f269d00ce1598017001a00f426e805700a602840528003071e145c07a8cad2aae15ac2c88599274a075c91487ea803f00340198057071e007a019c00d007a4b6c019801f8566007a019c00d007a4b6c174961f002e4e3426e803f00020024b85838708aa033c404842b00b200cc93884b52f9e00a437888ed0cf212941088207186e30ec5cf83fd10160424031833480675c2cb84810b0dd6618a00bc00d271a00f426e803300ae5c2c45b9407002e579c01a810b11da56d201ac03312be060c0068057271a137401f8009015a03dc010837f069100ce17480090002006c01f830f00260ae437b81d4803f000402e8454801b00fc00682e90002006c00982b9028a25e4122921710da2194164885111ca59c40ea8057002e5c24325922f069d005e01f80af2bce501c04d400d80120c3a000c0370096049405b800900024b4405640018002049405b810109ba003425280470a32145c01f80090096033c4049679002e5b6405480ab00b2060400f80d12f6200a4378862907e9005e4048073016e00fc02580ef01da005c5e2964b014d005e3f098411a0a14840e6400d80020404092803f0012137424a80031a32093c2988017015a03dc00688092cf1005e0928011816e03ea006c80900e600fc07787ff0fc23494682853d19e90006092800900e6137402592db016e036424f84a1002201f403d85172d7a315c070800d002e307400083bf00660cd419692d1070603ba019c01b05220a2c07f8ac1026d005e1cf820d01ba038c17283ca801b049407080b70096002405c80ad002e0bb4068821101b9002e055875304e254fa004c00b0082002405d807101260d3c08489a5126e017a005c34f00860024020801300160adc08881d480170424271800b01721f0c30896b900860104009801b005a003401982c904a62b4c05f82af028a0a141df82fd24260502004c009024a02dc271810100210026092800b008603bc03980b7007e012c01b80b90c22005c16181d50a420024503864f069d0026005811509c61d84a9b8009094900ce0218611007e015ca03895f3136515404d818119fe5c24c9c84970851002eb18800b032a010400a80bb01f2024c4d7400b801600cc01f82b8806704b4005c34f09c604a40198e492db618ec32083bf0086030c2da813100160064308921930d204cc39080348017392427181292db604c431d804300be5aa4025803715ce4b6c24f85172a06493c03a839f001501d603a80e306ee08b4115812b01a104c61b4837900ea249a019c12909c65b6c0618131077e010c09484950c8218ec00c861102660ad43af81e9069a620c01941338036138c30882b5089a0e3c1a7929b0ece277465e4131826248643088018826304a427196da8187030c1a7812909c60ad4b6d85b5008604c424a849b26664f8ca9b81d528ca0ada098d92b09c616a4b7680090ad619041b08773037104a609487c3294a0ad406182b8825b529416541298b26481a093c22d00dd049600a801882470d841b580828243613cb8440c5836a0312083c0bb002a0d7206bc03f1346035c4db405d80ba131205dc05d0175024e02e810680df0174037406b80ba01aa02fc05d00bd01ee03d809280fb01f404941018986024a070c101012500de01b8092816f02dc04940b18162024a025c04b012500160708004817f275c05f408b8ec2022a07ec0fd02dd03b62da81f0813703b40bf400dae160032001c0030135047e6a7801a823b485400d411b8af60fc208cc19507e1005e00b833082273cf400d40e581ca006a000c00100350446ca4801a8193032400d407b809601ea03ec04b00f901ce01f8072821f05f4099410d85d608fa085c0572b4d0426128801a820b24441f5944080e3017403841038eda211a05fc68d240e5a7c05f40fba8b2024a06bc34501ad03c614897d681cb03c40bb400581ca0012031c017012600b4971400d801a018a04bc00d012d016e006805a81ef00340af40f3801a1342078c00d09a903be006812681d300349444005801a0012072c00d0999038e0068150819f003406740e1801a100206ec00d23ed036e0068a3881af00349a640d5801a4c92062c00d2c6502fe00689248177003406240b9801a070a00dc00d003502b60068704813f0034383408d801a120a041c00d09090206006847e80eb0034131406f801a09a2035c00d04c1017e0068264805f00bc45488ab111e017a023d29529a654da022c1792a8900c6006836506e21212015c2311351007e391869129ed0076315801d102e204440e8cc6803b007440a881b1a510076661880d198900360068043000e52940068043000e04f40068043056e0ae405d8563001a010c00391f90126075413380d70569004667f8ae72a9a255c55c806a801b0114006803f00220a8c19f830f23f2024c10c93930262077ca9581728023250c006c30f001a035405c400d805603cc042806f0022011c16c80f3061e02140cf800d023e02fc03a400d81e647e4049802d0276021c43492a510ca47b4386800d03ce0a7ca4f40118056011400881df003a31bc0d8401d81e647e406e8092802347e404980f901e60c3c171802d00de04ec043886b0f4202144af8171010606a40d385e10886004424c8471011a1bfc07d87f5017e554c444899d02990046079830f23f2))) (q (ReplayFast.packedGroup 6 0x3405b8018801b000c07d80f6800b00040028015069e04240ca800d01760104187801b08960efc156800701f2024c8cc805f028a0a2c525400d800a006c22583bf18820032007c001019500360008005002a065400380f9012600340668099001e268a006c001000a065400a809301f21272002c019000a000410e800b800600fc07b91e500250016010800d0032004400c803f0572003400280098086006cb0f80f0800b000c006804325d621a49528559005a0c3c155834f0576042408e85e30226107410982328007000400280031012002c3eb4005801a00dc1de80050006202404482eb004a02bc0348032800b000401f8003000a202405d806d09c200ec21a804f00fd000e0018005001206f405b8027073201bc0938055015d000e4048009000600c404680270732036c0918035003e01aa004c001043a002404280450002007440480b90012021400b8027000a00fc05b80230056003c01e401d901202e4013922b1a4d002601388092456202405c8029002e009c0028ae500ca178400480b100be00748cc8e4b100100260008017000a2024004810708b6008c0074029901202e44048029000232fc65880390f46014201cc00100360bd41c085e7065600fc18940298002186c01f8612803b0dc41b1806e802f000400b801b077e113400e840502da2ce43d38050803b000400d83bf089a001440480b300820fcc0b480f300721e9417a40178052005c00e4029803a000401f957c803b000400e8029000a00d405d8091000d00760008029004e202400e926f008a0efc024852900761384107941080570e843b8806f0e2a0dc4401401d804e202400e4029804e202401f802924de0076915801c8053000400280b3080a0efc00d802900560a340158005016e006c22680270476300c706402b80020014059803f05a6179c17f40298002001400d83bf089a02cc2028027166232d429483db04121c6c32e4027800200144048029004e00fc05b80b3000e184c964802b003a49bc023817d12ed008e0be803f02a6008a023c001000e014405e80c68047043c011402b8002001401381c7037a001c028802b000200140138007008600fc40492c90c2602cc20280d31695008e93787ff100604bc01188ce807b025c0e48064804f00d401e8027005201c40498a6314c22064528403d8002202430d80270002001400d80bb000e024c122919900b60534229851e80574b540128104804f0004013803510120234002802b01764aec1f68977000d00d601a8004804f0014013803581620112013c0011012186c40480e907360e440148035021201c400280a3007a2b2453c8a83158e09544058a6b1596009c562403d800a028c01e8add14fa204456c8ae1004e29c4179801a807b0014406881715ae29ec56f8a8b004e09545374035901203a41cd802900e2298c52c881714c100a60028809006a00f40de8028807b000400280350146006c404803d016606cc0be800f0172199a01ec0051012049426480ba806b202401a803d24de25dc0064045800a02ec01b403d800200fc404800709920bac06a4039800220240b480d301e500de00280b7024900d6404800d006702e49bd402b800a202405d82ad011900a61ce80e8803f079c1539618800b0004002800712220094968400d8002001a002c0052482003400289bf101202e2006c0130002003c2028021001a007c14292eb061e21b43d192bd2ede0adc1d89168801b000400682af080900361578021000a0efc3d389c10d6e26fa002c001000a0142005c0010439001600580050272006c15783bf089a003416480c100250036000800500160abc0b7939902d9002e0008005001600340b6816f02fa4c62006c00b07ee45a2005c8090272027c01480d30806003400540299012027c09c840f0002202404f81c4800b000409c8285003620240208095055a635c1df87d7013e1134002803f268e01dc01080d31342267c65f81cb018a343c4ab85e701920caca8f82a2804300040284005800201044048004803f000402581fa801b310400b800d137d005e00080ea801b000401f80fc801727b4207881b1419002600082ff0f460eba001c36906ea020a000c00d0002000c038800b00ce216c433801300360004004842680170004084834e8007000400680710126006c01d962900060d5c00f800b004263dc00b40218006017c0004017877e002426e8a4d144a0f541f183c914a2298c527808d062e09d4404953f019d002e00f800d007613740058016803f0034004803b2c52000c072800100e2024c00d805f31ee292a005c05702b2023c00589572a9a09b49ec40178006002400684dd0002024c00d805f31ee0174ad28599263e02b40388a5e8007003401d962909ba0004049938d21120aa447a8159072e149c34b80170006017404585a1153d005e26e803b2c5242240ac82a90a4e079c02b80390242257c022827a801b003401e82b300664b6c01080f5001a00f4019801f002e137401f8003094a476cb84927119350086006803d00664b6c159938d09ba0084252863f30c5008626e80210b32136a010c4dd0042164426d40218066007c1598017001a145c01e92db271a137401f800903ce0b9c01480352d7603441b380e703ae0764aab95a10042165c31f9469094202b4b5f802b10864b9c040403583ce) (q (ReplayFast.packedGroup 3 0x940f581ed00f20fec2b780af29361cbc0b885cb0baa069c442887700c2040c114400f801a0054004803f00e10036004803f0031002e004803f024a000c0008085001200fc05d800d04ae096c08d800f02ce01c4005400d801200fc03880010232002401f808501760034008c00f02ce002a006c0050002000c0168009007e0464043886b0f42045c0d7400b800a26dc00494d3007e035c4d1846d32690026000821d000603dc005800909c23f82004c01300060014006800901ed002e0018001001a03dc00d800b017601c404986152332017cc7b80b514b1002e0018005001a03dc00580098012047c1a7400d802a) (ReplayFast.packedGroup 2 0x60004004803f0016003400a800f000a0bfc1a98107009a0042002c001000e001400d8013077e005c147800f001a00548cc98f7060605141a78635005d005e020830e802700040038001000a000c006809d027e002415692bb09c252ec00789b505d62444086931f2eb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39612 : (runProg 6 (evenMask 217) (s39612,get4 s39612 0) p39612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h56 h71 h74 h85 h98 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3259,(R (R Z7213 u10 10) u74 74),(R u1 Z3 1)⟩,⟨Z909,(R Z4871 u8 8),Z909,Z909⟩,⟨Z1539,Z5415,Z1539,Z1539⟩,⟨Z2451,(R Z6370 u104 104),Z2451,Z2451⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3465,(R Z7349 u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4983,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1655,Z5656,Z1655,Z1655⟩,⟨(R u37 Z2712 37),(R Z6727 u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z596,Z3692,(R Z7504 u104 104),Z596⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5084 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),(R Z5832 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2900,(R (R Z6859 u104 104) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R u71 Z755 71),Z4093,(R Z7775 u104 104),(R u71 Z755 71)⟩,⟨(R u27 Z1395 27),Z5282,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,(R Z6072 u104 104),Z2342,Z2342⟩,⟨(R u57 Z3116 57),(R Z6978 u116 116),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3288 u56 56),(R (R Z7245 u10 10) u74 74),(R u65 Z22 65)⟩,⟨Z936,(R Z4903 u8 8),Z936,Z936⟩,⟨(R u27 Z1560 27),Z5474,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),(R Z6572 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3539,(R Z7388 u116 116),(R u71 Z332 71)⟩,⟨(R u85 Z1123 85),(R Z5014 u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5720,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6763 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z645,Z3763,(R Z7543 u104 104),Z645⟩,⟨Z1247,Z5120,Z1247,Z1247⟩,⟨(R u44 Z2175 44),Z5866,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2938 121),Z6883,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z789,(R Z4715 u56 56),(R Z7805 u104 104),Z789⟩,⟨(R u91 Z1429 91),Z5327,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,(R (R Z6174 u10 10) u74 74),Z2368,Z2368⟩,⟨Z3167,(R Z7011 u104 104),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3310,(R (R Z7278 u10 10) u74 74),(R u1 Z90 1)⟩,⟨Z996,Z4931,Z996,Z996⟩,⟨(R u91 Z1598 91),Z5529,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2584 98),(R (R Z6616 u104 104) u116 116),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z393,Z3575,Z7435,Z393⟩,⟨Z1139,Z5035,Z1139,Z1139⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5749 u56 56),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2800,Z6788,Z2800,Z2800⟩⟩,⟨⟨Z679,Z3814,(R Z7656 u116 116),Z679⟩,⟨Z1307,(R (R Z5153 u36 36) u56 56),Z1307,Z1307⟩,⟨(R u44 Z2229 44),Z5985,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2974 121),Z6920,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z814,(R Z4766 u8 8),Z7836,Z814⟩,⟨Z1502,(R Z5369 u56 56),Z1502,Z1502⟩,⟨Z2403,(R (R Z6222 u10 10) u74 74),Z2403,Z2403⟩,⟨Z3197,(R Z7033 u116 116),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3357,Z7304,(R (R Z163 u8 8) u36 36)⟩,⟨Z1036,Z4949,Z1036,Z1036⟩,⟨Z1636,(R Z5594 u56 56),Z1636,Z1636⟩,⟨(R Z2642 u116 116),(R Z6674 u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3619,Z7474,(R u91 Z544 91)⟩,⟨Z1183,Z5056,Z1183,Z1183⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z5780 u36 36),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2834,(R Z6825 u116 116),Z2834,Z2834⟩⟩,⟨⟨Z713,Z3873,(R Z7682 u116 116),Z713⟩,⟨(R u91 Z1378 91),Z5201,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2290 37),(R (R Z6034 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6942 u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z830,(R Z4838 u8 8),Z830,Z830⟩,⟨Z1518,Z5392,Z1518,Z1518⟩,⟨Z2435,Z6314,Z2435,Z2435⟩,⟨Z3219,(R (R Z7191 u10 10) u74 74),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3264,(R (R (R Z7230 u10 10) u74 74) u104 104),(R u1 Z7 1)⟩,⟨Z920,(R (R Z4879 u8 8) u56 56),Z920,Z920⟩,⟨Z1543,Z5436,Z1543,Z1543⟩,⟨Z2455,Z6390,Z2455,Z2455⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3472,Z7367,(R (R Z270 u8 8) u38 38)⟩,⟨Z1107,(R Z4987 u56 56),Z1107,Z1107⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5688,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2732 101),(R (R Z6748 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3738,Z7510,(R (R Z614 u74 74) u108 108)⟩,⟨Z1234,Z5089,Z1234,Z1234⟩,⟨(R u121 Z2102 121),(R Z5843 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2910 u104 104) u116 116),Z6869,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4299 u56 56),Z7785,(R u71 Z761 71)⟩,⟨(R u27 Z1399 27),(R Z5294 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2351 u38 38),Z6080,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3132 121),Z6986,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3295,(R (R Z7259 u10 10) u74 74),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z954 27),Z4907,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1570 27),Z5485,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2532 121),Z6592,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3546,Z7400,(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u85 Z1127 85),(R Z5020 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1782,(R Z5728 u56 56),Z1782,Z1782⟩,⟨(R (R Z2779 u38 38) u56 56),Z6768,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z656,Z3789,Z7554,Z656⟩,⟨Z1251,Z5127,Z1251,Z1251⟩,⟨Z2188,Z5872,Z2188,Z2188⟩,⟨(R u121 Z2942 121),(R (R Z6905 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4741 u8 8) u36 36),(R Z7809 u104 104),(R Z799 u8 8)⟩,⟨Z1450,(R Z5342 u36 36),Z1450,Z1450⟩,⟨Z2376,(R (R Z6180 u10 10) u74 74),Z2376,Z2376⟩,⟨Z3175,(R Z7015 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3314,(R (R (R Z7283 u10 10) u74 74) u116 116),(R u1 Z104 1)⟩,⟨Z1004,Z4935,Z1004,Z1004⟩,⟨Z1617,(R Z5544 u36 36),Z1617,Z1617⟩,⟨(R Z2589 u116 116),(R Z6620 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3589,(R Z7453 u104 104),(R u1 Z417 1)⟩,⟨Z1148,Z5040,Z1148,Z1148⟩,⟨(R u37 Z1880 37),(R (R Z5757 u36 36) u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2804,Z6794,Z2804,Z2804⟩⟩,⟨⟨Z686,Z3824,(R Z7662 u104 104),Z686⟩,⟨(R Z1331 u10 10),(R Z5174 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2236 44),Z5994,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2978 121),Z6926,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z818,(R Z4792 u8 8),Z7840,Z818⟩,⟨Z1506,(R Z5376 u36 36),Z1506,Z1506⟩,⟨Z2411,(R (R Z6228 u10 10) u74 74),Z2411,Z2411⟩,⟨Z3201,(R (R Z7174 u10 10) u74 74),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3375,(R Z7312 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1040 u116 116),Z4958,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1643,Z5600,Z1643,Z1643⟩,⟨Z2649,(R Z6696 u116 116),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z554 91),Z3645,Z7478,(R u91 Z554 91)⟩,⟨(R u85 Z1189 85),Z5066,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1959 37),Z5789,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2841,Z6834,Z2841,Z2841⟩⟩,⟨⟨(R Z720 u74 74),Z3879,Z7700,(R Z720 u74 74)⟩,⟨(R u91 Z1382 91),Z5232,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),Z6044,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u44 Z3072 44),Z6947,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4851 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1526,Z5398,Z1526,Z1526⟩,⟨Z2439,(R Z6319 u104 104),Z2439,Z2439⟩,⟨Z3234,(R (R Z7197 u10 10) u74 74),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3270,(R (R Z7235 u10 10) u74 74),(R u1 Z11 1)⟩,⟨Z925,(R Z4887 u8 8),Z925,Z925⟩,⟨Z1547,(R Z5450 u56 56),Z1547,Z1547⟩,⟨Z2477,Z6458,Z2477,Z2477⟩⟩,⟨⟨Z288,Z3491,(R (R Z7373 u104 104) u116 116),Z288⟩,⟨Z1111,Z4996,Z1111,Z1111⟩,⟨(R u98 Z1750 98),Z5699,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u101 Z2740 101),(R (R Z6753 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z618,Z3746,Z7520,Z618⟩,⟨Z1239,Z5097,Z1239,Z1239⟩,⟨Z2117,(R Z5849 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z6873,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4563 u36 36),Z7789,(R u71 Z770 71)⟩,⟨(R u91 Z1421 91),Z5305,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2356,(R Z6086 u116 116),Z2356,Z2356⟩,⟨(R u121 Z3142 121),(R Z7001 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3300,(R (R Z7263 u10 10) u74 74),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4914,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1584 91),Z5492,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2545,(R Z6606 u104 104),Z2545,Z2545⟩⟩,⟨⟨(R u71 Z380 71),Z3563,Z7408,(R u71 Z380 71)⟩,⟨(R u85 Z1131 85),Z5026,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1788 u36 36),(R Z5734 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2790,Z6774,Z2790,Z2790⟩⟩,⟨⟨(R Z666 u69 69),Z3795,Z7559,(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5141,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2217 u108 108),(R (R Z5964 u10 10) u74 74),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z6911 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z804,(R Z4752 u8 8),(R (R Z7813 u104 104) u116 116),Z804⟩,⟨(R u85 Z1481 85),Z5352,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2380,(R (R Z6198 u10 10) u74 74),Z2380,Z2380⟩,⟨Z3186,Z7025,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3326,(R (R (R Z7288 u10 10) u74 74) u116 116),(R u65 Z118 65)⟩,⟨Z1008,Z4941,Z1008,Z1008⟩,⟨Z1623,Z5567,Z1623,Z1623⟩,⟨Z2604,(R Z6626 u104 104),Z2604,Z2604⟩⟩,⟨⟨(R Z455 u74 74),Z3598,Z7459,(R Z455 u74 74)⟩,⟨(R Z1173 u7 7),(R Z5047 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z1886 37),(R (R Z5764 u36 36) u56 56),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2819,Z6800,Z2819,Z2819⟩⟩,⟨⟨Z699,Z3837,Z7673,Z699⟩,⟨Z1355,Z5180,Z1355,Z1355⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6006,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2982 121),Z6930,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z822,(R Z4801 u8 8),(R Z7845 u116 116),Z822⟩,⟨Z1510,(R Z5381 u36 36),Z1510,Z1510⟩,⟨Z2420,Z6247,Z2420,Z2420⟩,⟨Z3205,(R (R (R Z7180 u10 10) u74 74) u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z184,Z3427,Z7318,Z184⟩,⟨(R u85 Z1072 85),Z4964,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1647,(R Z5610 u36 36),Z1647,Z1647⟩,⟨(R (R Z2668 u36 36) u56 56),Z6716,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨Z565,Z3661,Z7482,Z565⟩,⟨Z1201,Z5073,Z1201,Z1201⟩,⟨(R u37 Z1970 37),Z5799,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2853 u103 103),Z6850,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z724,Z3883,(R Z7719 u116 116),Z724⟩,⟨(R u91 Z1387 91),Z5241,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),Z6056,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3100 u116 116),Z6953,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z894,(R Z4857 u8 8),Z894,Z894⟩,⟨Z1531,Z5402,Z1531,Z1531⟩,⟨Z2443,Z6327,Z2443,Z2443⟩,⟨Z3240,(R (R Z7203 u10 10) u74 74),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3277,(R (R (R Z7240 u10 10) u74 74) u104 104),(R u1 Z17 1)⟩,⟨Z932,(R (R Z4899 u8 8) u56 56),Z932,Z932⟩,⟨Z1552,Z5462,Z1552,Z1552⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6464 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R Z296 u69 69),Z3527,Z7383,(R Z296 u69 69)⟩,⟨Z1115,Z5004,Z1115,Z1115⟩,⟨(R u98 Z1754 98),(R Z5714 u36 36),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2753,(R (R Z6759 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨Z640,Z3752,Z7536,Z640⟩,⟨Z1243,(R Z5111 u56 56),Z1243,Z1243⟩,⟨(R u98 Z2160 98),(R Z5853 u56 56),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2933 121),Z6877,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z780,(R Z4657 u56 56),Z7795,Z780⟩,⟨(R u91 Z1425 91),Z5320,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2362,Z6093,Z2362,Z2362⟩,⟨(R u121 Z3150 121),Z7006,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3304,(R (R (R (R Z7268 u10 10) u74 74) u104 104) u116 116),(R u65 Z67 65)⟩,⟨Z985,Z4921,Z985,Z985⟩,⟨(R u91 Z1591 91),(R Z5504 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2565 u34 34),(R Z6612 u104 104),(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u71 Z385 71),Z3569,Z7428,(R u71 Z385 71)⟩,⟨Z1135,Z5030,Z1135,Z1135⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5743 u56 56),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2795,Z6782,Z2795,Z2795⟩⟩,⟨⟨Z671,Z3809,Z7640,Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5146,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R (R Z6915 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z808,(R Z4759 u8 8),(R Z7817 u104 104),Z808⟩,⟨(R u85 Z1493 85),(R Z5363 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2389,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2389,Z2389⟩,⟨Z3193,Z7029,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3351,Z7298,(R u65 Z129 65)⟩,⟨Z1018,Z4945,Z1018,Z1018⟩,⟨Z1629,Z5578,Z1629,Z1629⟩,⟨Z2620,Z6655,Z2620,Z2620⟩⟩,⟨⟨(R u27 Z524 27),Z3614,(R (R Z7464 u104 104) u116 116),(R u27 Z524 27)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z5052 u56 56),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u101 Z1901 101),(R Z5771 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2829 u56 56),Z6820,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z706,Z3860,Z7677,Z706⟩,⟨(R u27 Z1363 27),(R Z5187 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2278 37),(R Z6016 u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6937,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z826,(R Z4826 u8 8),Z826,Z826⟩,⟨Z1514,(R Z5386 u56 56),Z1514,Z1514⟩,⟨(R Z2430 u103 103),Z6260,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3209,(R (R Z7185 u10 10) u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z188,Z3456,Z7338,Z188⟩,⟨(R u85 Z1083 85),Z4972,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1651,(R Z5628 u56 56),Z1651,Z1651⟩,⟨Z2700,Z6722,Z2700,Z2700⟩⟩,⟨⟨(R u44 Z583 44),Z3668,Z7486,(R u44 Z583 44)⟩,⟨Z1212,Z5079,Z1212,Z1212⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5820,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2858 u103 103),Z6854,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z747,Z3890,(R Z7771 u104 104),Z747⟩,⟨(R u91 Z1391 91),Z5252,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,Z6067,Z2325,Z2325⟩,⟨(R u57 Z3106 57),Z6973,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z904,(R (R Z4863 u8 8) u36 36),Z904,Z904⟩,⟨Z1535,Z5409,Z1535,Z1535⟩,⟨(R u44 Z2447 44),Z6360,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3247,(R (R Z7209 u10 10) u74 74),Z3247,Z3247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3260,(R (R Z7214 u10 10) u74 74),(R u1 Z4 1)⟩,⟨Z910,(R (R Z4872 u8 8) u56 56),Z910,Z910⟩,⟨Z1540,Z5417,Z1540,Z1540⟩,⟨(R u44 Z2452 44),(R Z6371 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3469,(R Z7362 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4984,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1656,Z5661,Z1656,Z1656⟩,⟨(R u37 Z2714 37),Z6728,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z608,Z3694,Z7506,Z608⟩,⟨(R (R Z1227 u8 8) u56 56),Z5085,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),(R Z5833 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6860 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z758 71),Z4095,Z7782,(R u71 Z758 71)⟩,⟨(R u27 Z1396 27),Z5289,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,Z6077,Z2345,Z2345⟩,⟨(R u57 Z3117 57),Z6979,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3291,(R (R Z7246 u10 10) u74 74),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z4904,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1564 27),(R Z5477 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2523 121),Z6578,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u71 Z334 71),Z3540,Z7389,(R u71 Z334 71)⟩,⟨(R u85 Z1124 85),(R Z5016 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5721 u56 56),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6764,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z647,Z3776,(R Z7544 u104 104),Z647⟩,⟨Z1248,Z5122,Z1248,Z1248⟩,⟨(R u44 Z2177 44),(R Z5869 u56 56),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2939 121),(R (R Z6901 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z793,(R Z4733 u8 8),(R Z7806 u104 104),Z793⟩,⟨(R u91 Z1430 91),Z5333,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2369,(R (R Z6177 u10 10) u74 74),Z2369,Z2369⟩,⟨Z3172,(R (R Z7012 u104 104) u116 116),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3311,(R (R (R Z7279 u10 10) u74 74) u116 116),(R u1 Z91 1)⟩,⟨Z999,Z4932,Z999,Z999⟩,⟨Z1606,(R Z5532 u36 36),Z1606,Z1606⟩,⟨Z2585,(R Z6617 u104 104),Z2585,Z2585⟩⟩,⟨⟨Z396,Z3577,Z7438,Z396⟩,⟨Z1140,Z5037,Z1140,Z1140⟩,⟨(R u98 Z1848 98),Z5750,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2801,(R Z6789 u116 116),Z2801,Z2801⟩⟩,⟨⟨Z680,Z3816,Z7657,Z680⟩,⟨(R Z1328 u10 10),(R Z5156 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u44 Z2230 44),Z5986,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2975 121),Z6921,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z815,(R (R Z4780 u8 8) u56 56),(R Z7837 u116 116),Z815⟩,⟨Z1503,Z5370,Z1503,Z1503⟩,⟨Z2404,(R (R Z6224 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3198,Z7034,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3359,Z7308,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1037 u116 116),Z4950,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1640,Z5595,Z1640,Z1640⟩,⟨(R Z2644 u116 116),(R Z6676 u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3620,(R Z7475 u116 116),(R u91 Z546 91)⟩,⟨(R u71 Z1184 71),Z5060,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1939 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2836,Z6826,Z2836,Z2836⟩⟩,⟨⟨Z717,Z3874,(R Z7683 u116 116),Z717⟩,⟨(R u91 Z1379 91),Z5205,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z6038,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,Z6943,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4845 u8 8) u56 56),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1519,(R Z5393 u56 56),Z1519,Z1519⟩,⟨(R u44 Z2436 44),Z6316,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3221,(R (R Z7193 u10 10) u74 74),Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3265,(R (R Z7232 u10 10) u74 74),(R u1 Z8 1)⟩,⟨Z921,(R Z4884 u8 8),Z921,Z921⟩,⟨Z1544,(R Z5439 u56 56),Z1544,Z1544⟩,⟨Z2464,Z6392,Z2464,Z2464⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3473,Z7368,(R (R Z271 u8 8) u38 38)⟩,⟨Z1108,Z4988,Z1108,Z1108⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5689 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2734 101),(R (R Z6749 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3739,Z7513,(R (R Z615 u74 74) u108 108)⟩,⟨Z1235,Z5090,Z1235,Z1235⟩,⟨(R u121 Z2106 121),Z5844,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6870 u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z764 71),Z4343,Z7786,(R u71 Z764 71)⟩,⟨(R u27 Z1400 27),Z5296,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2353 u38 38),Z6081,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3136 121),(R Z6988 u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z35,Z3297,(R (R Z7260 u10 10) u74 74),Z35⟩,⟨(R u91 Z964 91),Z4910,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1571 27),Z5489,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2537 u97 97),Z6594,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3547,(R Z7403 u104 104),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u85 Z1128 85),Z5021,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1785,Z5729,Z1785,Z1785⟩,⟨Z2780,Z6770,Z2780,Z2780⟩⟩,⟨⟨Z660,Z3792,Z7555,Z660⟩,⟨Z1252,(R Z5134 u56 56),Z1252,Z1252⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R (R Z6906 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4744 u8 8),(R Z7810 u104 104),(R Z801 u8 8)⟩,⟨(R Z1469 u21 21),Z5347,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2377,(R (R Z6186 u10 10) u74 74),Z2377,Z2377⟩,⟨Z3178,Z7022,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3315,(R (R Z7284 u10 10) u74 74),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1005,Z4937,Z1005,Z1005⟩,⟨Z1620,(R Z5546 u36 36),Z1620,Z1620⟩,⟨Z2594,(R Z6622 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z443 65),Z3591,Z7455,(R u65 Z443 65)⟩,⟨Z1155,Z5041,Z1155,Z1155⟩,⟨(R u37 Z1881 37),(R Z5761 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2805,Z6795,Z2805,Z2805⟩⟩,⟨⟨Z687,Z3830,(R (R Z7663 u104 104) u116 116),Z687⟩,⟨Z1344,Z5176,Z1344,Z1344⟩,⟨(R u44 Z2239 44),Z5996,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2979 121),Z6927,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z819,(R Z4794 u8 8),Z7841,Z819⟩,⟨Z1507,(R Z5377 u36 36),Z1507,Z1507⟩,⟨Z2412,Z6237,Z2412,Z2412⟩,⟨Z3202,(R (R Z7176 u10 10) u74 74),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z173,Z3376,Z7314,Z173⟩,⟨(R Z1041 u116 116),Z4959,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1644,Z5601,Z1644,Z1644⟩,⟨Z2651,(R Z6698 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z555 91),Z3647,(R Z7479 u116 116),(R u91 Z555 91)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z5067,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u37 Z1960 37),(R Z5792 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2845,(R Z6835 u116 116),Z2845,Z2845⟩⟩,⟨⟨Z721,Z3880,(R Z7701 u116 116),Z721⟩,⟨(R u91 Z1383 91),Z5235,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z6046,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3074,Z6948,Z3074,Z3074⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4854 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1528,(R Z5399 u56 56),Z1528,Z1528⟩,⟨(R u44 Z2440 44),(R Z6320 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3235,(R (R (R Z7198 u10 10) u74 74) u116 116),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3271,(R (R Z7236 u10 10) u74 74),(R u1 Z13 1)⟩,⟨Z927,(R (R Z4894 u8 8) u56 56),Z927,Z927⟩,⟨Z1548,Z5452,Z1548,Z1548⟩,⟨(R (R Z2482 u104 104) u108 108),Z6460,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z289,Z3495,(R Z7374 u104 104),Z289⟩,⟨Z1112,Z4997,Z1112,Z1112⟩,⟨(R u98 Z1751 98),(R Z5709 u36 36),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6755 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z621,Z3747,(R Z7531 u104 104),Z621⟩,⟨Z1240,(R Z5098 u56 56),Z1240,Z1240⟩,⟨(R u44 Z2118 44),Z5850,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2930 121),(R Z6874 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z773,(R (R Z4573 u36 36) u56 56),(R Z7791 u116 116),Z773⟩,⟨(R u91 Z1422 91),Z5310,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2358,(R Z6088 u116 116),Z2358,Z2358⟩,⟨(R u121 Z3143 121),Z7003,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3301,(R (R Z7264 u10 10) u74 74),(R u65 Z62 65)⟩,⟨(R u91 Z977 91),Z4916,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1585 91),Z5494,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2552,(R Z6607 u104 104),Z2552,Z2552⟩⟩,⟨⟨(R u71 Z381 71),Z3564,Z7409,(R u71 Z381 71)⟩,⟨Z1132,Z5027,Z1132,Z1132⟩,⟨Z1791,Z5735,Z1791,Z1791⟩,⟨Z2792,(R Z6775 u116 116),Z2792,Z2792⟩⟩,⟨⟨(R Z668 u69 69),Z3799,Z7560,(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5143,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2219 u108 108),Z5966,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z6912 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z805,(R Z4755 u8 8),(R (R Z7814 u104 104) u116 116),Z805⟩,⟨(R u85 Z1482 85),Z5356,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2381,(R (R Z6200 u10 10) u74 74),Z2381,Z2381⟩,⟨Z3187,Z7026,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R (R Z7290 u10 10) u74 74),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1009,(R Z4942 u36 36),Z1009,Z1009⟩,⟨Z1626,(R Z5568 u56 56),Z1626,Z1626⟩,⟨Z2616,(R Z6627 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u27 Z518 27),Z3602,Z7460,(R u27 Z518 27)⟩,⟨(R (R Z1174 u7 7) u21 21),Z5048,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5765 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2821,Z6801,Z2821,Z2821⟩⟩,⟨⟨Z700,Z3840,(R Z7674 u116 116),Z700⟩,⟨(R Z1356 u74 74),(R Z5183 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6008,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6932,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z823,(R Z4802 u8 8),Z7846,Z823⟩,⟨Z1511,Z5382,Z1511,Z1511⟩,⟨Z2421,Z6248,Z2421,Z2421⟩,⟨Z3206,(R (R Z7182 u10 10) u74 74),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z185,Z3437,Z7319,Z185⟩,⟨(R u85 Z1073 85),Z4967,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1648,(R Z5612 u36 36),Z1648,Z1648⟩,⟨(R (R Z2670 u36 36) u56 56),Z6717,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨Z570,Z3663,(R Z7483 u116 116),Z570⟩,⟨Z1202,Z5075,Z1202,Z1202⟩,⟨(R u37 Z1972 37),(R Z5811 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2855 u103 103),Z6851,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z727,Z3884,Z7721,Z727⟩,⟨(R u91 Z1388 91),Z5244,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z6060,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3102 u108 108) u116 116),Z6954,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z896,(R Z4858 u8 8),Z896,Z896⟩,⟨Z1532,(R Z5404 u56 56),Z1532,Z1532⟩,⟨Z2444,Z6330,Z2444,Z2444⟩,⟨Z3241,(R (R Z7204 u10 10) u74 74),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3280,(R (R Z7242 u10 10) u74 74),(R u1 Z18 1)⟩,⟨Z933,(R (R Z4900 u8 8) u56 56),Z933,Z933⟩,⟨(R u27 Z1554 27),(R Z5468 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6476,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z297 u69 69),Z3531,(R Z7384 u116 116),(R Z297 u69 69)⟩,⟨(R Z1117 u21 21),Z5005,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u98 Z1758 98),(R Z5716 u36 36),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2760,(R (R (R Z6760 u10 10) u74 74) u116 116),Z2760,Z2760⟩⟩,⟨⟨Z642,Z3753,Z7537,Z642⟩,⟨Z1244,Z5115,Z1244,Z1244⟩,⟨(R (R Z2166 u74 74) u108 108),Z5854,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2934 121),(R Z6878 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z781,(R Z4659 u56 56),Z7796,Z781⟩,⟨(R u91 Z1426 91),Z5321,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2365,Z6094,Z2365,Z2365⟩,⟨Z3155,Z7007,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3305,(R (R (R Z7269 u10 10) u74 74) u104 104),(R u98 (R u65 Z68 65) 98)⟩,⟨Z989,Z4924,Z989,Z989⟩,⟨(R u91 Z1592 91),(R Z5505 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2573 98),(R (R Z6613 u104 104) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u71 Z387 71),Z3570,Z7429,(R u71 Z387 71)⟩,⟨Z1136,(R Z5032 u56 56),Z1136,Z1136⟩,⟨(R (R Z1813 u97 97) u103 103),Z5745,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2796,Z6784,Z2796,Z2796⟩⟩,⟨⟨Z673,Z3810,(R Z7652 u104 104),Z673⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5148 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2224 44),Z5976,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2955 57),(R (R Z6916 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z809,(R Z4761 u8 8),(R Z7833 u116 116),Z809⟩,⟨Z1496,Z5364,Z1496,Z1496⟩,⟨Z2394,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2394,Z2394⟩,⟨Z3194,Z7030,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R Z7299 u104 104),(R u65 Z130 65)⟩,⟨Z1021,Z4946,Z1021,Z1021⟩,⟨Z1630,Z5579,Z1630,Z1630⟩,⟨Z2632,Z6656,Z2632,Z2632⟩⟩,⟨⟨(R u27 Z531 27),Z3615,(R Z7465 u104 104),(R u27 Z531 27)⟩,⟨(R u85 Z1178 85),(R Z5053 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z5774 u36 36),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨(R Z2830 u56 56),(R Z6821 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z707,Z3861,(R Z7678 u116 116),Z707⟩,⟨(R u27 Z1365 27),(R Z5188 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2281 37),Z6018,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6938 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z827,(R Z4827 u8 8),Z827,Z827⟩,⟨Z1515,Z5387,Z1515,Z1515⟩,⟨(R Z2432 u103 103),(R Z6262 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3210,(R (R Z7186 u10 10) u74 74),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z189,Z3460,(R Z7339 u116 116),Z189⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4976,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1652,(R Z5634 u56 56),Z1652,Z1652⟩,⟨(R u37 Z2703 37),(R Z6723 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u44 Z584 44),Z3689,Z7488,(R u44 Z584 44)⟩,⟨(R Z1222 u8 8),Z5081,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5824 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2887,Z6855,Z2887,Z2887⟩⟩,⟨⟨(R Z749 u7 7),(R Z4021 u8 8),(R (R Z7772 u104 104) u116 116),(R Z749 u7 7)⟩,⟨(R u91 Z1392 91),Z5255,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨(R u57 Z3110 57),(R Z6974 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z905,(R (R (R Z4864 u8 8) u36 36) u56 56),Z905,Z905⟩,⟨Z1536,(R Z5412 u56 56),Z1536,Z1536⟩,⟨(R u44 Z2448 44),Z6366,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3251,(R (R Z7210 u10 10) u74 74),Z3251,Z3251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3262,(R (R Z7227 u10 10) u74 74),(R u1 Z5 1)⟩,⟨Z913,(R Z4876 u8 8),Z913,Z913⟩,⟨Z1541,Z5431,Z1541,Z1541⟩,⟨(R u44 Z2453 44),(R Z6372 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z247,Z3470,Z7364,Z247⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨Z1657,(R Z5667 u36 36),Z1657,Z1657⟩,⟨(R Z2722 u21 21),Z6729,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z612 u74 74),Z3696,Z7507,(R Z612 u74 74)⟩,⟨Z1231,Z5086,Z1231,Z1231⟩,⟨(R u121 Z2096 121),(R Z5834 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6861 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4107 u56 56),(R Z7783 u116 116),(R u71 Z759 71)⟩,⟨(R u27 Z1397 27),Z5292,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,Z6078,Z2348,Z2348⟩,⟨(R u57 Z3118 57),Z6980,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3292,(R (R Z7247 u10 10) u74 74),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z4905,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1565 27),Z5478,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z6580,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u71 Z343 71),Z3543,Z7395,(R u71 Z343 71)⟩,⟨(R u85 Z1125 85),(R (R Z5017 u36 36) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5725,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6765,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z648,Z3780,(R Z7545 u104 104),Z648⟩,⟨Z1249,(R Z5123 u56 56),Z1249,Z1249⟩,⟨(R u44 Z2179 44),(R Z5870 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2940 121),(R (R Z6902 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z796,(R Z4735 u8 8),(R Z7807 u104 104),Z796⟩,⟨Z1446,Z5337,Z1446,Z1446⟩,⟨Z2371,(R (R Z6178 u10 10) u74 74),Z2371,Z2371⟩,⟨Z3173,(R Z7013 u104 104),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3312,(R (R Z7280 u10 10) u74 74),(R u1 Z92 1)⟩,⟨Z1001,(R Z4933 u56 56),Z1001,Z1001⟩,⟨Z1608,Z5535,Z1608,Z1608⟩,⟨(R u98 Z2586 98),(R Z6618 u104 104),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R Z405 u104 104),Z3578,(R Z7440 u116 116),(R Z405 u104 104)⟩,⟨Z1141,(R Z5038 u56 56),Z1141,Z1141⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5751,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2802,Z6790,Z2802,Z2802⟩⟩,⟨⟨Z681,Z3817,Z7658,Z681⟩,⟨Z1329,Z5170,Z1329,Z1329⟩,⟨(R u44 Z2233 44),Z5987,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2976 121),Z6923,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z816,(R Z4788 u8 8),(R Z7838 u116 116),Z816⟩,⟨Z1504,(R Z5374 u36 36),Z1504,Z1504⟩,⟨Z2406,(R (R Z6225 u10 10) u74 74),Z2406,Z2406⟩,⟨Z3199,Z7036,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3372,Z7309,(R Z165 u36 36)⟩,⟨(R Z1038 u116 116),Z4955,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1641,Z5596,Z1641,Z1641⟩,⟨(R Z2645 u116 116),(R Z6690 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3642,Z7476,(R u91 Z548 91)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5061,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u101 Z1940 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2837,Z6830,Z2837,Z2837⟩⟩,⟨⟨(R Z718 u74 74),Z3875,Z7685,(R Z718 u74 74)⟩,⟨(R u91 Z1380 91),Z5211,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2299,Z6041,Z2299,Z2299⟩,⟨(R u44 Z3066 44),Z6944,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4847 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1520,Z5394,Z1520,Z1520⟩,⟨Z2437,(R Z6317 u104 104),Z2437,Z2437⟩,⟨Z3231,(R (R (R Z7194 u10 10) u74 74) u104 104),Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3267,(R (R Z7233 u10 10) u74 74),(R u1 Z9 1)⟩,⟨Z922,(R (R Z4885 u8 8) u56 56),Z922,Z922⟩,⟨Z1545,Z5441,Z1545,Z1545⟩,⟨Z2465,Z6394,Z2465,Z2465⟩⟩,⟨⟨(R Z272 u38 38),Z3475,(R Z7371 u104 104),(R Z272 u38 38)⟩,⟨Z1109,Z4994,Z1109,Z1109⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5691,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6750 u10 10) u74 74),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3742,Z7516,(R Z616 u108 108)⟩,⟨Z1237,Z5091,Z1237,Z1237⟩,⟨(R u121 Z2109 121),(R Z5847 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2914 57),Z6871,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4355 u56 56),(R Z7787 u116 116),(R u71 Z765 71)⟩,⟨(R u27 Z1402 27),Z5300,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2354 u38 38),Z6083,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3137 121),Z6989,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3298,(R (R (R Z7261 u10 10) u74 74) u116 116),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),Z4912,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1572 27),(R Z5490 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,Z6596,Z2541,Z2541⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3548,Z7405,(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u85 Z1129 85),Z5022,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1786 u36 36),Z5730,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2784,(R Z6771 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z663,Z3793,Z7556,Z663⟩,⟨Z1253,Z5136,Z1253,Z1253⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨(R u121 Z2944 121),(R (R Z6908 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4746 u8 8),(R Z7811 u104 104),(R Z802 u8 8)⟩,⟨Z1470,(R Z5348 u56 56),Z1470,Z1470⟩,⟨Z2378,(R (R Z6188 u10 10) u74 74),Z2378,Z2378⟩,⟨Z3180,(R Z7023 u116 116),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3316,(R (R Z7285 u10 10) u74 74),(R u65 Z116 65)⟩,⟨Z1006,Z4939,Z1006,Z1006⟩,⟨Z1621,(R Z5548 u36 36),Z1621,Z1621⟩,⟨Z2597,(R Z6624 u104 104),Z2597,Z2597⟩⟩,⟨⟨(R u65 Z447 65),Z3593,Z7456,(R u65 Z447 65)⟩,⟨(R (R Z1169 u7 7) u21 21),Z5042,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u37 Z1883 37),(R Z5762 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2806,Z6797,Z2806,Z2806⟩⟩,⟨⟨Z691,Z3833,(R Z7664 u104 104),Z691⟩,⟨Z1351,Z5177,Z1351,Z1351⟩,⟨(R u44 Z2242 44),(R Z5998 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2980 121),(R Z6928 u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z820,(R (R Z4795 u8 8) u56 56),(R Z7843 u116 116),Z820⟩,⟨Z1508,(R (R Z5378 u36 36) u56 56),Z1508,Z1508⟩,⟨Z2415,Z6238,Z2415,Z2415⟩,⟨Z3203,(R (R Z7177 u10 10) u74 74),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z174,Z3378,Z7315,Z174⟩,⟨(R u85 Z1069 85),(R Z4962 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1645,Z5606,Z1645,Z1645⟩,⟨Z2656,(R (R Z6714 u10 10) u74 74),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z557 91),Z3649,Z7480,(R u91 Z557 91)⟩,⟨(R u71 Z1193 71),Z5070,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z1961 37),Z5793,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,Z6837,Z2847,Z2847⟩⟩,⟨⟨(R Z722 u74 74),Z3881,Z7702,(R Z722 u74 74)⟩,⟨(R u91 Z1384 91),Z5236,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z6053,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3091,Z6950,Z3091,Z3091⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4855 u8 8) u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1529,Z5400,Z1529,Z1529⟩,⟨(R u44 Z2441 44),Z6325,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3236,(R (R Z7199 u10 10) u74 74),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3274,(R (R Z7237 u10 10) u74 74),(R u1 Z15 1)⟩,⟨Z930,(R Z4895 u8 8),Z930,Z930⟩,⟨Z1549,Z5457,Z1549,Z1549⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6461 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z293,Z3496,(R Z7375 u104 104),Z293⟩,⟨Z1113,(R Z4998 u56 56),Z1113,Z1113⟩,⟨(R u98 Z1752 98),(R Z5710 u36 36),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z634,Z3749,Z7533,Z634⟩,⟨Z1241,Z5100,Z1241,Z1241⟩,⟨(R u44 Z2129 44),Z5851,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2931 121),Z6875,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z777,(R (R Z4575 u36 36) u56 56),(R Z7792 u116 116),Z777⟩,⟨(R u91 Z1423 91),Z5316,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2359,Z6090,Z2359,Z2359⟩,⟨(R u121 Z3144 121),Z7004,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3302,(R (R (R Z7266 u10 10) u74 74) u104 104),(R u65 Z64 65)⟩,⟨(R u91 Z980 91),(R Z4917 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1586 91),Z5496,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2554,(R Z6608 u104 104),Z2554,Z2554⟩⟩,⟨⟨(R u71 Z382 71),Z3566,Z7410,(R u71 Z382 71)⟩,⟨Z1133,Z5028,Z1133,Z1133⟩,⟨Z1799,Z5736,Z1799,Z1799⟩,⟨Z2793,Z6776,Z2793,Z2793⟩⟩,⟨⟨(R Z669 u69 69),Z3803,Z7564,(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5144 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2220 u108 108),Z5970,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2951 57),(R (R (R Z6913 u10 10) u74 74) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z806,(R Z4756 u8 8),(R Z7815 u104 104),Z806⟩,⟨Z1483,(R Z5359 u56 56),Z1483,Z1483⟩,⟨Z2382,(R (R (R Z6201 u10 10) u74 74) u104 104),Z2382,Z2382⟩,⟨Z3188,(R Z7027 u116 116),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R (R Z7291 u10 10) u74 74),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1011,Z4943,Z1011,Z1011⟩,⟨Z1627,Z5569,Z1627,Z1627⟩,⟨Z2618,Z6653,Z2618,Z2618⟩⟩,⟨⟨(R u27 Z520 27),Z3603,(R Z7462 u104 104),(R u27 Z520 27)⟩,⟨(R u85 Z1175 85),Z5049,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),(R Z5769 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,Z6803,Z2824,Z2824⟩⟩,⟨⟨Z701,Z3841,Z7675,Z701⟩,⟨(R Z1357 u74 74),Z5184,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6010,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6934,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z824,(R (R Z4809 u8 8) u56 56),Z7848,Z824⟩,⟨Z1512,Z5383,Z1512,Z1512⟩,⟨Z2424,Z6251,Z2424,Z2424⟩,⟨Z3207,(R (R Z7183 u10 10) u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z186,Z3441,(R Z7335 u104 104),Z186⟩,⟨(R u85 Z1077 85),Z4970,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1649,(R (R Z5613 u36 36) u56 56),Z1649,Z1649⟩,⟨(R (R Z2672 u36 36) u56 56),Z6719,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u44 Z572 44),Z3665,(R Z7484 u116 116),(R u44 Z572 44)⟩,⟨Z1203,Z5076,Z1203,Z1203⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5813 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2856 u103 103),(R Z6852 u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z728,Z3886,(R Z7728 u116 116),Z728⟩,⟨(R u91 Z1389 91),Z5245,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z6065,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3103 u108 108) u116 116),Z6956,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z898,(R (R Z4860 u8 8) u36 36),Z898,Z898⟩,⟨Z1533,Z5406,Z1533,Z1533⟩,⟨Z2445,Z6356,Z2445,Z2445⟩,⟨Z3245,(R (R Z7206 u10 10) u74 74),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3283,(R (R Z7243 u10 10) u74 74),(R u65 Z19 65)⟩,⟨Z934,(R Z4901 u8 8),Z934,Z934⟩,⟨(R u27 Z1558 27),(R (R Z5469 u36 36) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),Z6498,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z298 u69 69),Z3536,Z7385,(R Z298 u69 69)⟩,⟨Z1121,(R Z5008 u56 56),Z1121,Z1121⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5717,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2762,(R (R Z6761 u10 10) u74 74),Z2762,Z2762⟩⟩,⟨⟨Z643,Z3754,(R Z7540 u104 104),Z643⟩,⟨Z1245,Z5116,Z1245,Z1245⟩,⟨Z2170,(R Z5857 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2935 121),(R Z6879 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z783,(R Z4693 u56 56),(R Z7803 u104 104),Z783⟩,⟨(R u91 Z1427 91),Z5322,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2366,Z6100,Z2366,Z2366⟩,⟨Z3158,Z7008,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3307,(R (R (R Z7270 u10 10) u74 74) u104 104),(R u98 (R u65 Z71 65) 98)⟩,⟨Z992,Z4928,Z992,Z992⟩,⟨(R u91 Z1596 91),Z5516,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,(R (R Z6614 u104 104) u116 116),Z2574,Z2574⟩⟩,⟨⟨Z390,Z3572,Z7431,Z390⟩,⟨Z1137,Z5033,Z1137,Z1137⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5747 u56 56),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2797,(R Z6785 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z674,Z3811,Z7654,Z674⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5150 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2226 44),Z5982,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2956 57),Z6917,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z811,(R Z4763 u8 8),Z7834,Z811⟩,⟨Z1500,Z5365,Z1500,Z1500⟩,⟨Z2398,(R (R Z6216 u10 10) u74 74),Z2398,Z2398⟩,⟨Z3195,(R Z7031 u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z141,Z3353,Z7301,Z141⟩,⟨Z1026,Z4947,Z1026,Z1026⟩,⟨Z1631,Z5587,Z1631,Z1631⟩,⟨Z2639,(R Z6660 u116 116),Z2639,Z2639⟩⟩,⟨⟨Z534,Z3616,(R Z7466 u104 104),Z534⟩,⟨(R u71 Z1180 71),Z5054,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z5775 u36 36) u56 56),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R Z2831 u56 56),Z6823,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z711,Z3866,Z7679,Z711⟩,⟨(R u27 Z1372 27),Z5190,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2284 37),Z6022,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6940,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z828,(R (R Z4834 u8 8) u56 56),Z828,Z828⟩,⟨Z1516,Z5388,Z1516,Z1516⟩,⟨(R Z2433 u103 103),(R Z6264 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3211,(R (R Z7188 u10 10) u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z190,Z3462,Z7340,Z190⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4977,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1653,Z5636,Z1653,Z1653⟩,⟨(R u37 Z2706 37),Z6725,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u44 Z585 44),Z3690,Z7501,(R u44 Z585 44)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5082,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5828 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2889,(R Z6857 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u71 Z752 71),(R Z4023 u8 8),(R Z7773 u104 104),(R u71 Z752 71)⟩,⟨(R u91 Z1393 91),(R Z5264 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,(R Z6070 u104 104),Z2335,Z2335⟩,⟨(R u57 Z3111 57),Z6976,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z906,(R (R Z4865 u8 8) u36 36),Z906,Z906⟩,⟨Z1537,(R Z5413 u56 56),Z1537,Z1537⟩,⟨Z2449,Z6368,Z2449,Z2449⟩,⟨Z3257,(R (R (R Z7211 u10 10) u74 74) u116 116),Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3263,(R (R Z7229 u10 10) u74 74),(R u1 Z6 1)⟩,⟨Z916,(R Z4878 u8 8),Z916,Z916⟩,⟨Z1542,Z5432,Z1542,Z1542⟩,⟨(R u44 Z2454 44),Z6384,(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3471,Z7365,(R (R Z269 u8 8) u38 38)⟩,⟨Z1106,Z4986,Z1106,Z1106⟩,⟨Z1658,Z5687,Z1658,Z1658⟩,⟨(R u101 Z2729 101),Z6730,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3727,Z7509,(R (R Z613 u74 74) u108 108)⟩,⟨Z1233,Z5087,Z1233,Z1233⟩,⟨(R u121 Z2100 121),(R Z5839 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2909 u104 104),(R Z6862 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z760,(R Z4297 u56 56),Z7784,Z760⟩,⟨(R u27 Z1398 27),Z5293,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2350 u38 38),Z6079,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3123 57),Z6983,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3293,(R (R (R Z7257 u10 10) u74 74) u104 104),(R u65 Z31 65)⟩,⟨(R u27 Z947 27),Z4906,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u27 Z1566 27),(R Z5484 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z6590,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3545,Z7399,(R u71 (R Z347 u69 69) 71)⟩,⟨(R u85 Z1126 85),(R Z5018 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1765,Z5727,Z1765,Z1765⟩,⟨(R Z2778 u38 38),Z6767,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z654,Z3786,Z7552,Z654⟩,⟨Z1250,Z5125,Z1250,Z1250⟩,⟨Z2181,(R Z5871 u56 56),Z2181,Z2181⟩,⟨(R u121 Z2941 121),(R (R Z6903 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4740 u8 8),(R (R Z7808 u104 104) u116 116),(R Z798 u8 8)⟩,⟨Z1447,Z5341,Z1447,Z1447⟩,⟨Z2374,(R (R Z6179 u10 10) u74 74),Z2374,Z2374⟩,⟨Z3174,(R Z7014 u104 104),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3313,(R (R Z7281 u10 10) u74 74),(R u1 Z103 1)⟩,⟨Z1002,Z4934,Z1002,Z1002⟩,⟨Z1614,(R Z5543 u36 36),Z1614,Z1614⟩,⟨(R u98 Z2587 98),(R Z6619 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z406,Z3579,Z7442,Z406⟩,⟨Z1147,Z5039,Z1147,Z1147⟩,⟨(R u37 Z1879 37),Z5752,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2803,Z6791,Z2803,Z2803⟩⟩,⟨⟨Z685,Z3823,(R Z7661 u104 104),Z685⟩,⟨(R Z1330 u10 10),Z5173,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2235 44),Z5988,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2977 121),(R Z6924 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z817,(R (R Z4789 u8 8) u36 36),(R Z7839 u116 116),Z817⟩,⟨Z1505,(R Z5375 u36 36),Z1505,Z1505⟩,⟨Z2407,(R (R Z6226 u10 10) u74 74),Z2407,Z2407⟩,⟨Z3200,(R (R Z7173 u10 10) u74 74),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3373,Z7311,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1039 u116 116),Z4957,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1642,(R Z5598 u36 36),Z1642,Z1642⟩,⟨Z2646,(R Z6693 u116 116),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z550 91),Z3644,Z7477,(R u91 Z550 91)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5062,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u101 Z1941 101),(R Z5787 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2839,Z6833,Z2839,Z2839⟩⟩,⟨⟨(R Z719 u74 74),Z3876,Z7699,(R Z719 u74 74)⟩,⟨(R u91 Z1381 91),Z5228,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),Z6043,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3069 44),Z6945,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4850 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1524,Z5397,Z1524,Z1524⟩,⟨Z2438,(R Z6318 u104 104),Z2438,Z2438⟩,⟨Z3233,(R (R Z7196 u10 10) u74 74),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3268,(R (R (R Z7234 u10 10) u74 74) u116 116),(R u1 Z10 1)⟩,⟨Z924,(R Z4886 u8 8),Z924,Z924⟩,⟨Z1546,Z5443,Z1546,Z1546⟩,⟨Z2471,Z6396,Z2471,Z2471⟩⟩,⟨⟨Z287,Z3489,(R Z7372 u104 104),Z287⟩,⟨Z1110,Z4995,Z1110,Z1110⟩,⟨(R u98 Z1749 98),Z5695,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u101 Z2738 101),(R (R Z6752 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3743,Z7519,(R (R Z617 u74 74) u108 108)⟩,⟨Z1238,Z5095,Z1238,Z1238⟩,⟨(R Z2112 u97 97),(R Z5848 u56 56),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2923 57),Z6872,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u71 Z768 71),(R Z4515 u36 36),Z7788,(R u71 Z768 71)⟩,⟨(R u27 Z1404 27),Z5304,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2355 u38 38),Z6084,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3138 121),Z6990,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3299,(R (R Z7262 u10 10) u74 74),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),Z4913,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1580 91),Z5491,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2542,(R Z6605 u104 104),Z2542,Z2542⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3550,Z7406,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u85 Z1130 85),(R Z5025 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1787 u36 36),Z5733,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2786,Z6773,Z2786,Z2786⟩⟩,⟨⟨(R Z665 u69 69),Z3794,Z7558,(R Z665 u69 69)⟩,⟨Z1254,Z5140,Z1254,Z1254⟩,⟨Z2214,(R (R Z5962 u10 10) u74 74),Z2214,Z2214⟩,⟨(R u121 Z2945 121),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4747 u8 8) u56 56),(R (R Z7812 u104 104) u116 116),(R Z803 u8 8)⟩,⟨(R u85 Z1475 85),Z5349,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2379,(R (R Z6190 u10 10) u74 74),Z2379,Z2379⟩,⟨Z3181,Z7024,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,(R (R (R Z7287 u10 10) u74 74) u116 116),(R u65 Z117 65)⟩,⟨Z1007,Z4940,Z1007,Z1007⟩,⟨Z1622,(R Z5550 u36 36),Z1622,Z1622⟩,⟨Z2600,(R Z6625 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z450 65),Z3596,Z7458,(R u65 Z450 65)⟩,⟨(R (R Z1171 u7 7) u21 21),(R Z5043 u56 56),(R (R Z1171 u7 7) u21 21),(R (R Z1171 u7 7) u21 21)⟩,⟨(R u37 Z1885 37),(R Z5763 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2817,(R Z6798 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z694 u10 10),Z3835,(R Z7665 u104 104),(R Z694 u10 10)⟩,⟨(R Z1354 u74 74),Z5178,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5999 u104 104),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z6929,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z821,(R Z4800 u8 8),(R Z7844 u116 116),Z821⟩,⟨Z1509,(R Z5380 u36 36),Z1509,Z1509⟩,⟨Z2418,Z6245,Z2418,Z2418⟩,⟨Z3204,(R (R Z7179 u10 10) u74 74),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z176,Z3380,Z7317,Z176⟩,⟨(R u85 Z1070 85),Z4963,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1646,Z5607,Z1646,Z1646⟩,⟨Z2662,Z6715,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z558 91),Z3651,Z7481,(R u91 Z558 91)⟩,⟨(R u71 Z1194 71),Z5071,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z1969 37),(R Z5798 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,(R Z6848 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z723 u74 74),Z3882,Z7703,(R Z723 u74 74)⟩,⟨(R u91 Z1385 91),Z5240,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),Z6055,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z6951 u104 104),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z883,(R Z4856 u8 8),Z883,Z883⟩,⟨Z1530,Z5401,Z1530,Z1530⟩,⟨(R u44 Z2442 44),Z6326,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3239,(R (R Z7200 u10 10) u74 74),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3276,(R (R Z7239 u10 10) u74 74),(R u1 Z16 1)⟩,⟨Z931,(R (R Z4898 u8 8) u56 56),Z931,Z931⟩,⟨Z1550,(R Z5460 u56 56),Z1550,Z1550⟩,⟨(R Z2485 u104 104),(R Z6463 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R Z295 u69 69),Z3512,(R Z7376 u104 104),(R Z295 u69 69)⟩,⟨Z1114,Z4999,Z1114,Z1114⟩,⟨(R u98 Z1753 98),(R Z5712 u36 36),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6758 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z639,Z3750,Z7534,Z639⟩,⟨Z1242,Z5108,Z1242,Z1242⟩,⟨(R u98 Z2148 98),Z5852,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2932 121),Z6876,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z778,(R Z4583 u36 36),Z7794,Z778⟩,⟨(R u91 Z1424 91),(R Z5317 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,Z6092,Z2361,Z2361⟩,⟨(R u121 Z3149 121),(R Z7005 u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3303,(R (R (R Z7267 u10 10) u74 74) u104 104),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z982 91),Z4919,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1590 91),(R Z5503 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2559,(R Z6610 u104 104),Z2559,Z2559⟩⟩,⟨⟨(R u71 Z384 71),Z3568,(R Z7426 u104 104),(R u71 Z384 71)⟩,⟨Z1134,Z5029,Z1134,Z1134⟩,⟨Z1811,Z5737,Z1811,Z1811⟩,⟨Z2794,Z6779,Z2794,Z2794⟩⟩,⟨⟨(R Z670 u69 69),Z3805,Z7565,(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5145,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2221 u108 108),Z5972,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z6914 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z807,(R Z4757 u8 8),(R Z7816 u104 104),Z807⟩,⟨(R u85 Z1487 85),Z5360,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2388,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2388,Z2388⟩,⟨Z3192,Z7028,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,Z7296,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1016,Z4944,Z1016,Z1016⟩,⟨Z1628,Z5572,Z1628,Z1628⟩,⟨Z2619,Z6654,Z2619,Z2619⟩⟩,⟨⟨(R u27 Z522 27),Z3613,(R Z7463 u104 104),(R u27 Z522 27)⟩,⟨(R u85 Z1176 85),(R Z5051 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1892 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2827 u56 56),Z6804,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z705,Z3854,Z7676,Z705⟩,⟨(R Z1358 u74 74),Z5185,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2276,(R Z6014 u116 116),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6935,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z825,(R Z4815 u8 8),(R Z7849 u116 116),Z825⟩,⟨Z1513,Z5385,Z1513,Z1513⟩,⟨(R Z2429 u103 103),Z6258,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3208,(R (R (R Z7184 u10 10) u74 74) u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z187,Z3443,Z7337,Z187⟩,⟨(R u85 Z1081 85),Z4971,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1650,Z5625,Z1650,Z1650⟩,⟨(R (R Z2673 u36 36) u56 56),Z6720,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z582,Z3666,(R Z7485 u116 116),Z582⟩,⟨Z1206,Z5077,Z1206,Z1206⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5819 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2857 u103 103),Z6853,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z745 u7 7),Z3888,(R Z7770 u104 104),(R Z745 u7 7)⟩,⟨(R u91 Z1390 91),Z5247,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z6066,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z6957,Z3105,Z3105⟩⟩,⟨⟨Z901,(R (R Z4861 u8 8) u36 36),Z901,Z901⟩,⟨Z1534,(R Z5408 u56 56),Z1534,Z1534⟩,⟨(R u44 Z2446 44),Z6358,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3246,(R (R (R Z7207 u10 10) u74 74) u104 104),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3286 u56 56),(R (R (R Z7244 u10 10) u74 74) u116 116),(R u65 Z21 65)⟩,⟨Z935,(R Z4902 u8 8),Z935,Z935⟩,⟨(R u27 Z1559 27),Z5473,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R Z6570 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3538,Z7386,(R u71 Z331 71)⟩,⟨(R u85 Z1122 85),(R Z5013 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5718,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2771,(R (R Z6762 u10 10) u74 74),Z2771,Z2771⟩⟩,⟨⟨Z644,Z3756,(R Z7541 u104 104),Z644⟩,⟨Z1246,Z5119,Z1246,Z1246⟩,⟨(R u44 Z2172 44),(R Z5863 u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2937 121),Z6881,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z787,(R Z4713 u56 56),(R (R Z7804 u104 104) u116 116),Z787⟩,⟨(R u91 Z1428 91),(R Z5323 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R (R Z6173 u10 10) u74 74),Z2367,Z2367⟩,⟨Z3166,(R Z7010 u104 104),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z88,Z3309,(R (R (R Z7271 u10 10) u74 74) u104 104),Z88⟩,⟨Z995,Z4929,Z995,Z995⟩,⟨(R u91 Z1597 91),Z5525,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2577 98),(R (R Z6615 u104 104) u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z391,Z3574,Z7432,Z391⟩,⟨Z1138,Z5034,Z1138,Z1138⟩,⟨(R Z1815 u97 97),(R Z5748 u56 56),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2799,Z6787,Z2799,Z2799⟩⟩,⟨⟨Z675,Z3813,Z7655,Z675⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5152 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2227 44),Z5984,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2973 121),Z6918,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z812,(R (R Z4764 u8 8) u56 56),Z7835,Z812⟩,⟨Z1501,Z5366,Z1501,Z1501⟩,⟨Z2401,(R (R (R Z6218 u10 10) u74 74) u116 116),Z2401,Z2401⟩,⟨Z3196,(R Z7032 u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3355,(R Z7303 u116 116),(R Z162 u8 8)⟩,⟨Z1029,(R Z4948 u56 56),Z1029,Z1029⟩,⟨Z1632,Z5591,Z1632,Z1632⟩,⟨(R Z2641 u116 116),Z6666,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3617,(R Z7467 u104 104),(R u91 Z541 91)⟩,⟨(R u71 Z1182 71),Z5055,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z5779 u36 36) u56 56),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2833,Z6824,Z2833,Z2833⟩⟩,⟨⟨Z712,Z3868,Z7680,Z712⟩,⟨(R u27 Z1377 27),(R Z5198 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z6024,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6941,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z829,(R Z4836 u8 8),Z829,Z829⟩,⟨Z1517,Z5390,Z1517,Z1517⟩,⟨(R Z2434 u103 103),Z6286,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3214,(R (R Z7190 u10 10) u74 74),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z191,Z3463,Z7347,Z191⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4979,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1654,Z5644,Z1654,Z1654⟩,⟨(R u37 Z2708 37),Z6726,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z586 u10 10),Z3691,Z7503,(R Z586 u10 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5083,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5829,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2894,(R Z6858 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z754,(R (R Z4033 u8 8) u56 56),(R Z7774 u104 104),Z754⟩,⟨Z1394,Z5277,Z1394,Z1394⟩,⟨Z2341,(R Z6071 u104 104),Z2341,Z2341⟩,⟨(R u57 Z3112 57),Z6977,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z907,(R Z4869 u8 8),Z907,Z907⟩,⟨Z1538,(R Z5414 u56 56),Z1538,Z1538⟩,⟨Z2450,(R Z6369 u104 104),Z2450,Z2450⟩,⟨Z3258,(R (R Z7212 u10 10) u74 74),Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39612 ok39612)
